"""
    $(@__MODULE__)

This packages provides several mutable and immutable collections that
can hold a fixed or limited (small) number of elements and are much more efficient
than `Set` and `Vector`, for example. This applies in particular to the immutable
variants because they don't allocate if `isbitstype` holds for the element type.
At present, `FixedVector`, `SmallVector`, `SmallDict` and `SmallSet` and their
mutable counterparts are defined as well as `PackedVector` and `SmallBitSet`.

If the package `BangBang.jl` is loaded, then many functions defined by
this package are also available in `!!`-form. For example, `setindex!!`
with a `SmallVector` as first argument calls [`setindex`](@ref).

Bounds checking can be skipped for the functions defined in this package
by using the `@inbounds` macro.

See [`AbstractFixedVector`](@ref), [`AbstractSmallDict`](@ref),
[`AbstractSmallSet`](@ref), [`AbstractSmallVector`](@ref),
[`PackedVector`](@ref), [`SmallBitSet`](@ref),
`Base.@inbounds`, `Base.isbitstype`,
[Section "BangBang support"](@ref sec-bangbang).
"""
module SmallCollections

using Base: @propagate_inbounds, @assume_effects, Fix1, Fix2, BitInteger, OneTo
using Base: _InitialValue as Void

if VERSION > v"1.13-"
    using Base: AbstractOneTo
else
    const AbstractOneTo = OneTo
end

using Random: Random, AbstractRNG, SamplerType

using BitIntegers: AbstractBitSigned, AbstractBitUnsigned,
    UInt256, UInt512, UInt1024

using EmulatedBitIntegers: EmulatedBitIntegers, EmulatedInteger, zext

using LinearAlgebra: dot

dot_fast(v, w) = dot(v, w)
dot_fast(x::Number, y::Number) = @fastmath conj(x)*y

"""
    $(@__MODULE__).AbstractBitInteger

This type is the union of `Base.BitInteger`, `BitIntegers.AbstractBitSigned`
and `BitIntegers.AbstractBitUnsigned`.
"""
const AbstractBitInteger = Union{BitInteger,AbstractBitSigned,AbstractBitUnsigned}

const HWType = Union{Base.HWReal, Bool, Char, Enum}

inttype(TM) = signed(uinttype(TM))

@generated uinttype(::Val{M}) where M = Symbol(:UInt, max(8, nextpow(2, M)))

function uinttype(::Type{T}) where T
    @assert ishwtype(T)
    uinttype(Val(8*sizeof(T)))
end

@inline function smallint(N::Int)
    if N <= typemax(Int8)
        Int8(N)
    elseif N <= typemax(Int16)
        Int16(N)
    elseif N <= typemax(Int32)
        Int32(N)
    else
        Int64(N)
    end
end

export capacity, fasthash

capacity(::T) where T = capacity(T)
capacity(::Type) = error("capacity not defined for this type")

fasthash(x) = fasthash(x, UInt(0))

"""
    $(@__MODULE__).element_type(itr) -> Type
    $(@__MODULE__).element_type(::Type) -> Type

Return the element type of an iterator or its type. This differs from `eltype`
in that the element type of a `Tuple` or `NamedTuple` is determined via `promote_type`
instead of `promote_typejoin`. For all other iterators there is no difference.

See also `Base.eltype`, `Base.promote_type`, `Base.promote_typejoin`.

# Example
```jldoctest
julia> eltype((1, 2, 3.0))
Real

julia> $(@__MODULE__).element_type((1, 2, 3.0))
Float64
```
"""
element_type(::I) where I = element_type(I)
element_type(::Type{Union{}}) = error("not defined")   # for JET analysis
element_type(::Type{I}) where I = eltype(I)
element_type(::Type{<:Tuple{Vararg{T}}}) where T = T
element_type(::Type{<:Tuple{Vararg{T}}}) where T <: Pair = T

@assume_effects :foldable function element_type(::Type{I}) where I <: Union{Tuple,NamedTuple}
    promote_type(fieldtypes(I)...)
end

@assume_effects :foldable function element_type(::Type{I}) where I <: Tuple{Vararg{Pair}}
    K = promote_type(map(first∘fieldtypes, fieldtypes(I))...)
    V = promote_type(map(last∘fieldtypes, fieldtypes(I))...)
    Pair{K,V}
end

ntuple(f, n) = Base.ntuple(f, n)
@inline @generated ntuple(f, ::Val{N}) where N = :(Base.Cartesian.@ntuple $(Int(N)) i -> f($(typeof(N))(i)))

@noinline keyerror(key) = throw(KeyError(key))
@noinline dimensionmismatch(msg) = throw(DimensionMismatch(msg))
@noinline overflowerror(msg) = throw(OverflowError(msg))
@noinline boundserror(itr, n) = throw(BoundsError(itr, n))

if Sys.ARCH in (:x86_64, :i686)
    include("arch/x86_init.jl")
else
    const HAS_BEXTR = false
    const HAS_PEXT = @static VERSION < v"1.14-" ? false : Base.@cpu_supports arm64 "sve-bitperm"
    const HAS_COMPRESS = false
end

include("bits.jl")

include("mapstyle.jl")

include("smallbitset.jl")

include("fixedvector.jl")
include("staticvectors.jl")

include("smallvector.jl")
include("mutablesmallvector.jl")
include("packedvector.jl")
include("fixedsmallvector.jl")
include("smalldict.jl")
include("smallset.jl")

if Sys.ARCH in (:x86_64, :i686)
    include("arch/x86.jl")
else
    hasshuffle(::Val, ::Type, ::Val) = false
end

if VERSION > v"1.11-alpha"
    eval(Expr(:public, :default, :isfasttype, :FixedVectorStyle, :SmallVectorStyle,
        :MapStyle, :LazyStyle, :EagerStyle, :RigidStyle, :StrictStyle, :Inbounds, :padtail,
        :AbstractFixedOrSmallVector, :AbstractFixedOrSmallOrPackedVector, :getindex0,
        :unsafe_delete, :unsafe_push,
        :bitsize, :unsafe_shl, :unsafe_lshr, :blsi, :blsr, :blsmsk, :pdep, :pext))
end

end
