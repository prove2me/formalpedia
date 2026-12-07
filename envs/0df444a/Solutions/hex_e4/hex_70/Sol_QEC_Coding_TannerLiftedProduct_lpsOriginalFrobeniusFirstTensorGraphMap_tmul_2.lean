-- Prove2me | solution 2 for QEC.Coding.TannerLiftedProduct.lpsOriginalFrobeniusFirstTensorGraphMap_tmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:48:19.800215+00:00
-- url     : https://prove2.me/submissions/1d5a1745-b332-4be4-be94-7b1e1bebc072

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
