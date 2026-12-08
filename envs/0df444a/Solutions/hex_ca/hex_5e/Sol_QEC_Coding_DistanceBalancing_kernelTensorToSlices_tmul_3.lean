-- Prove2me | solution 3 for QEC.Coding.DistanceBalancing.kernelTensorToSlices_tmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:12:35.135496+00:00
-- url     : https://prove2.me/submissions/fb382b80-444e-4c2d-b7d1-e6d6e2498f70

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold kernelTensorToSlices; try unfold ZMod; first | rfl | ring | abel | norm_num | simp_all | grind)
