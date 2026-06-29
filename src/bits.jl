"""
    $(@__MODULE__).bitsize(T::Type) -> Int
    $(@__MODULE__).bitsize(x::T) where T -> Int

Return the size of the internal binary representation of `T` in bits.
For `Bool` the function returns `1`.

See also `Base.sizeof`.
"""
bitsize(::T) where T = bitsize(T)

if VERSION < v"1.14-"
    bitsize(::Type{T}) where T = 8*sizeof(T)
else
    function bitsize(::Type{T}) where T
        if isprimitivetype(T)
            bitsizeof(T)
        else
            @assert isstructtype(T) && fieldcount(T) == 1
            bitsize(fieldtype(T, 1))
        end
    end
end

bitsize(::Type{Bool}) = 1
bitsize(::Type{T}) where T <: EmulatedInteger = EmulatedBitIntegers.bits(T)

llvm_type(::Type{Float16}) = "half"
llvm_type(::Type{Float32}) = "float"
llvm_type(::Type{Float64}) = "double"
llvm_type(::Type{T}) where T <: Union{Bool, AbstractBitInteger, Char, Enum} = string('i', 8*sizeof(T))

function llvm_type(N, ::Type{T}) where T
    if T <: AbstractFloat
        string('v', N, 'f', bitsize(T))
    else
        string('v', N, 'i', 8*sizeof(T))
    end
end

if VERSION > v"1.13-"
    @generated function llvm_range(x::T, ::Val{RANGE}) where {T <: AbstractBitInteger, RANGE}
        lo::T, hi::T = extrema(RANGE::UnitRange)
        hi += one(T)
        hi == lo && return :(x)
        L = llvm_type(T)
        ir = """
            define range($L $lo, $hi) $L @f($L %x) alwaysinline {
                ret $L %x
            }
        """
        quote
            Base.llvmcall(($ir, "f"), T, Tuple{T}, x)
        end
    end
else
    llvm_range(x::AbstractBitInteger, @nospecialize ::Val) = x
end

llvm_range(x::EmulatedInteger, @nospecialize ::Val) = x

"""
    $(@__MODULE__).top_set_bit(x::AbstractBitInteger) -> Int

Return the position of the highest set bit in `x` (counting from `1`),
or return `0` if `x` is `0`.

This function is analogous to Julia's internal function `Base.top_set_bit`,
but it is also fast and correct for bit integers defined by `BitIntegers.jl`.

See also `Base.top_set_bit`, [`$(@__MODULE__).AbstractBitInteger`](@ref).
"""
top_set_bit(x::T) where T <: AbstractBitInteger = bitsize(T) - leading_zeros(x)

"""
    $(@__MODULE__).unsafe_shl(x::U, i::Integer) where U <: AbstractBitInteger -> U

This is a fast, but unsafe version of the left bit shift operator `x << i`.
The shift `i` is assumed to be between `0` and `bitsize(x)-1`.

See also [`$(@__MODULE__).bitsize`](@ref), [`$(@__MODULE__).AbstractBitInteger`](@ref).
"""
@generated function unsafe_shl(x::U, i::Integer) where U <: AbstractBitInteger
    b = bitsize(U)
    ir = """
        %r = shl i$b %0, %1
        ret i$b %r
    """
    quote
        $(Expr(:meta, :inline))
        Base.llvmcall($ir, U, Tuple{U, U}, x, i % U)
    end
end

"""
    $(@__MODULE__).unsafe_lshr(x::U, i::Integer) where U <: AbstractBitInteger -> U

This is a fast, but unsafe version of the logical (or unsigned) right bit shift operator `x >>> i`.
The shift `i` is assumed to be between `0` and `bitsize(x)-1`.

See also [`$(@__MODULE__).bitsize`](@ref), [`$(@__MODULE__).AbstractBitInteger`](@ref).
"""
@generated function unsafe_lshr(x::U, i::Integer) where U <: AbstractBitInteger
    b = bitsize(U)
    ir = """
        %r = lshr i$b %0, %1
        ret i$b %r
    """
    quote
        $(Expr(:meta, :inline))
        Base.llvmcall($ir, U, Tuple{U, U}, x, i % U)
    end
end

"""
    $(@__MODULE__).blsi(x::T) where T <: Integer -> T

Extract the lowest set bit of `x`.
For hardware integers, this compiles to a single `BLSI` instruction from the
[BMI1](https://en.wikipedia.org/wiki/X86_Bit_manipulation_instruction_set#BMI1_(Bit_Manipulation_Instruction_Set_1))
instruction set on `x86_64` and `i686` machines.

See also [`$(@__MODULE__).blsr`](@ref), [`$(@__MODULE__).blsmsk`](@ref).
"""
blsi(x::Integer) = x & -x

"""
    $(@__MODULE__).blsr(x::T) where T <: Integer -> T

Reset the lowest set bit of `x`.
For hardware integers, this compiles to a single `BLSR` instruction from the
[BMI1](https://en.wikipedia.org/wiki/X86_Bit_manipulation_instruction_set#BMI1_(Bit_Manipulation_Instruction_Set_1))
instruction set on `x86_64` and `i686` machines.

See also [`$(@__MODULE__).blsi`](@ref), [`$(@__MODULE__).blsmsk`](@ref).
"""
blsr(x::Integer) = x & (x-one(x))

"""
    $(@__MODULE__).blsmsk(x::T) where T <: Integer -> T

Get the bit mask up to lowest set bit of `x`.
For hardware integers, this compiles to a single `BLSMSK` instruction from the
[BMI1](https://en.wikipedia.org/wiki/X86_Bit_manipulation_instruction_set#BMI1_(Bit_Manipulation_Instruction_Set_1))
instruction set on `x86_64` and `i686` machines.

See also [`$(@__MODULE__).blsi`](@ref), [`$(@__MODULE__).blsr`](@ref).
"""
blsmsk(x::Integer) = x ⊻ (x-one(x))

if VERSION > v"1.14-"
    @generated function pdep_uint(x::U, y::U) where U <: Unsigned
        llvm_pdep = string("llvm.pdep.i", bitsize(U))
        quote
            ccall(($llvm_pdep,), llvmcall, U, (U, U), x, y)
        end
    end
elseif @isdefined pdep_uint
    function pdep_uint(x::U, y::U) where U <: Unsigned
        a = zero(U)
        while !iszero(y)
            b = blsi(y)
            a |= b & -(isodd(x) % U)
            y ⊻= b
            x >>>= 1
        end
        a
    end
end

if VERSION > v"1.14-"
    @generated function pext_uint(x::U, y::U) where U <: Unsigned
        llvm_pext = string("llvm.pext.i", bitsize(U))
        quote
            ccall(($llvm_pext,), llvmcall, U, (U, U), x, y)
        end
    end
elseif @isdefined pext_uint
    function pext_uint(x::U, y::U) where U <: Unsigned
        a = zero(y)
        c = one(y)
        while !iszero(y)
            b = blsi(y)
            y ⊻= b
            a |= ifelse(iszero(b & x), zero(c), c)
            c <<= 1
        end
        a
    end
end

"""
    $(@__MODULE__).pdep(x::Unsigned, y::U) where U <: Unsigned -> U

Assume that `y` has exactly `m` `1`-bits. Then `pdep(x, y)` replaces these bits by the `m` lowest bits
of `x` (in order) and returns the result. The remaining bits of `x` are ignored.

On `x86_64` and `i686` machines, this function uses the corresponding instruction from the
[BMI2](https://en.wikipedia.org/wiki/X86_Bit_manipulation_instruction_set#BMI2) instruction set
if possible. Efficient instructions may also exist for `aarch64` and `riscv64` architectures.
Without hardware support this function is much slower.
"""
function pdep(x::Unsigned, y::U) where U <: Unsigned
    @inline
    N = bitsize(U)
    if N <= bitsize(UInt)
        pdep_uint(x % U, y)
    elseif ispow2(N)
        V = uinttype(Val(N ÷ 2))
        y_lo, y_hi = reinterpret(Tuple{V, V}, y)
        x_lo = x % V
        x_hi = (x >> count_ones(y_lo)) % V
        reinterpret(U, (pdep(x_lo, y_lo), pdep(x_hi, y_hi)))
    else
        V = uinttype(Val(N))
        pdep(x % V, y % V) % U
    end
end

"""
    $(@__MODULE__).pext(x::Unsigned, y::U) where U <: Unsigned -> U

The bits in `x` corresponding to the `1`-bits in `y` are compressed to the lowest bits of the result;
the higher bits are set to `0`.

On `x86_64` and `i686` machines, this function uses the corresponding instruction from the
[BMI2](https://en.wikipedia.org/wiki/X86_Bit_manipulation_instruction_set#BMI2) instruction set
if possible. Efficient instructions may also exist for `aarch64` and `riscv64` architectures.
Without hardware support this function is much slower.
"""
function pext(x::Unsigned, y::U) where U <: Unsigned
    @inline
    N = bitsize(U)
    if N <= bitsize(UInt)
        pext_uint(x % U, y)
    elseif ispow2(N)
        V = uinttype(Val(bitsize(U) ÷ 2))
        x_lo, x_hi = reinterpret(Tuple{V, V}, x % U)
        y_lo, y_hi = reinterpret(Tuple{V, V}, y)
        a_lo, a_hi = pext(x_lo, y_lo), pext(x_hi, y_hi)
        a_lo | (a_hi % U) << count_ones(y_lo)
    else
        V = uinttype(Val(N))
        pext(x % V, y % V) % U
    end
end

function unsafe_div(x::U, y::V) where {U <: Unsigned, V <: Unsigned}
    W = promote_type(U, V)
    if W <: Union{UInt8, UInt16, UInt32}
        Base.llvmcall("""
                %a = udiv i32 %0, %1
                ret i32 %a
            """, UInt32, Tuple{UInt32, UInt32}, x % UInt32, y % UInt32) % U
    elseif W == UInt64
        Base.llvmcall("""
                %a = udiv i64 %0, %1
                ret i64 %a
            """, UInt64, Tuple{UInt64, UInt64}, x % UInt64, y % UInt64) % U
    else
        div(x, y)
    end
end

function unsafe_rem(x::BitInteger, y::Base.BitUnsigned32)
    Base.llvmcall("""
            %a = srem i64 %0, %1
            ret i64 %a
        """, Int64, Tuple{Int64, Int64}, x, y % Int64)
end

function unsafe_rem(x::T, y::Union{UInt8, UInt16}) where T <: Base.BitSigned32
    Base.llvmcall("""
            %a = srem i32 %0, %1
            ret i32 %a
        """, Int32, Tuple{Int32, Int32}, x % Int32, y % Int32) % T
end

function unsafe_rem(x::UInt64, y::Base.BitUnsigned32)
    Base.llvmcall("""
            %a = urem i64 %0, %1
            ret i64 %a
        """, UInt64, Tuple{UInt64, UInt64}, x, y % UInt64)
end

function unsafe_rem(x::T, y::Base.BitUnsigned32) where T <: Base.BitUnsigned32
    Base.llvmcall("""
            %a = urem i32 %0, %1
            ret i32 %a
        """, UInt32, Tuple{UInt32, UInt32}, x % UInt32, y % UInt32) % T
end

unsafe_rem(x::Integer, y::Unsigned) = rem(x, y)

function unsafe_mod(x::Integer, y::T) where T <: Unsigned
    r = unsafe_rem(x, y)
    ifelse(r < 0, r % T + y, r % T)
end

function unsafe_mod1(x::Integer, y::T) where T <: Unsigned
    r = unsafe_rem(x, y)
    ifelse(r <= 0, r % T + y, r % T)
end

unsafe_int(x::Integer) = x % Int
unsafe_int(x) = Int(x)

function unsafe_length(r::OrdinalRange{T}) where T <: Union{AbstractBitInteger,Bool,Char}
    r0, s, r1 = ifelse(signbit(step(r)),
        (last(r), unsigned(-step(r)), first(r)),
        (first(r), unsigned(step(r)), last(r)))
    n = unsafe_div(unsigned(r1-r0), s) % Int + 1
    ifelse(r0 <= r1, n, 0)
end

unsafe_length(r::OrdinalRange) = length(r)

unsafe_rem(x, ::Type{T}) where T = rem(x, T)
unsafe_rem(x, ::Type{T}) where {S <: Unsigned, T <: EmulatedInteger{S}}  = reinterpret(T, x % S)
