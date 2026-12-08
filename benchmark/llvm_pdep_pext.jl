# benchmarking of `pdep` and `pext` from SmallCollections
# against the LLVM intrinsics (LLVM 23 or higher)

using BitIntegers, Chairmarks
import SmallCollections as SC

@show VERSION

@assert VERSION > v"1.14-" "LLVM $(Base.libllvm_version) does not support `pdep` and `pext`"

@generated function pdep(x::U, y::U) where U <: Unsigned
    llvm_pdep = string("llvm.pdep.i", bitsizeof(U))
    quote
        @inline
        ccall(($llvm_pdep,), llvmcall, U, (U, U), x, y)
    end
end

@generated function pext(x::U, y::U) where U <: Unsigned
    llvm_pext = string("llvm.pext.i", bitsizeof(U))
    quote
        @inline
        ccall(($llvm_pext,), llvmcall, U, (U, U), x, y)
    end
end

@define_integers 160
@define_integers 440

println("pdep: LLVM | SmallCollections")
println("pext: LLVM | SmallCollections")

for U in [UInt8, UInt16, UInt32, UInt64, UInt128, UInt256, UInt512, UInt1024, UInt160, UInt440]
    @show U
    x, y = rand(NTuple{2, U})
    @assert pdep(x, y) == SC.pdep(x, y)
    display(@b pdep($x, $y), SC.pdep($x, $y))
    @assert pext(x, y) == SC.pext(x, y)
    display(@b pext($x, $y), SC.pext($x, $y))
end
