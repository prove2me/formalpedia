-- Prove2me | solution 3 for QEC.Coding.TannerLiftedProduct.lpsOriginalFrobeniusFirstTensorGraphMap_tmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:06:51.536193+00:00
-- url     : https://prove2.me/submissions/933ad41f-ee61-4218-8e46-e151a0c8b6d4

import Definitions.hex_fe.hex_92.Def_QEC_Coding_ExpanderCodes_LPSOriginalRelativeGaussFrobeniusFiber
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Definitions.hex_e2.hex_20.Def_QEC_Coding_ExpanderCodes_LPSOriginalRelativeGaussJointFiber
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open scoped TensorProduct
noncomputable section
theorem solution
    (p : ℕ) (K : Type*) [Field K] [Fact p.Prime] [CharP K p]
    [Algebra (ZMod p) K] (a b : K) :
    lpsOriginalFrobeniusFirstTensorGraphMap p K (a ⊗ₜ[ZMod p] b) = a * b^p := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold lpsOriginalFrobeniusFirstTensorGraphMap; try unfold ZMod; first | rfl | omega | ring | norm_num | simp_all | grind)
