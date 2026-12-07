-- Prove2me | solution 2 for QEC.Coding.DistanceBalancing.kernelTensorToSlices_tmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:56:48.40448+00:00
-- url     : https://prove2.me/submissions/900ef982-90e2-4793-acdf-c9fbe29077d9

import Definitions.hex_96.hex_df.Def_QEC_Coding_CodeReduction_DistanceBalancing_Core
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.Dimension.Constructions
import Definitions.hex_57.hex_6a.Def_QEC_Coding_CodeReduction_DistanceBalancing_Dimension
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.DistanceBalancing
universe u
open scoped TensorProduct
variable {xZero xOne xTwo classicalBit classicalCheck : Type u}
variable [Fintype xZero] [DecidableEq xZero]
variable [Fintype xOne] [DecidableEq xOne]
variable [Fintype xTwo] [DecidableEq xTwo]
variable [Fintype classicalBit] [DecidableEq classicalBit]
variable [Fintype classicalCheck] [DecidableEq classicalCheck]
variable (D : Data xZero xOne xTwo classicalBit classicalCheck)
theorem solution
    (h : (sourceChainComplex D).middleHomology)
    (w : ClassicalKernel D) :
    kernelTensorToSlices D (h ⊗ₜ[ZMod 2] w) = fun a ↦ w.1 a • h := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
