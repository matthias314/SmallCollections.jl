using CpuId: cpufeature, CpuFeature, __ECX

if cpufeature(:BMI1)
    const llvm_bextr = string("llvm.x86.bmi.bextr.", 8*sizeof(UInt))

    bextr(x::U, y::Unsigned) where U <: Union{UInt8,UInt16,UInt32,UInt} =
        ccall((llvm_bextr,), llvmcall, UInt, (UInt, UInt), x % UInt, y % UInt) % U

    const HAS_BEXTR = true
else
    const HAS_BEXTR = false
end

if VERSION < v"1.14-" && cpufeature(:BMI2)
    const llvm_pdep = string("llvm.x86.bmi.pdep.", 8*sizeof(UInt))
    const llvm_pext = string("llvm.x86.bmi.pext.", 8*sizeof(UInt))

    pdep_uint(x::U, y::U) where U <: Union{UInt8, UInt16, UInt32, UInt} =
        ccall((llvm_pdep,), llvmcall, UInt, (UInt, UInt), x % UInt, y % UInt) % U

    pext_uint(x::U, y::U) where U <: Union{UInt8, UInt16, UInt32, UInt} =
        ccall((llvm_pext,), llvmcall, UInt, (UInt, UInt), x % UInt, y % UInt) % U
end

const HAS_PEXT = cpufeature(:BMI2)

const AVX512VBMI2 = CpuFeature(0x0000_0007, 0x00, __ECX, 6)
const HAS_COMPRESS = cpufeature(:AVX512VL) || cpufeature(AVX512VBMI2)
