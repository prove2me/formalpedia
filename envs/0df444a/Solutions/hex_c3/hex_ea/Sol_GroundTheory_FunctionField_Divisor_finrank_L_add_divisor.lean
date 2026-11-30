-- Prove2me | solution 1 for GroundTheory.FunctionField.Divisor.finrank_L_add_divisor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:53:25.114138+00:00
-- url     : https://prove2.me/submissions/660df93c-66b3-4188-b8ec-ad67ce0adf60

import Mathlib
import Definitions.hex_ae.hex_b7.Def_GroundTheory_FunctionField_PlaceDefs
import Definitions.hex_b7.hex_17.Def_GroundTheory_FunctionField_PlaceBasic
import Definitions.hex_0a.hex_a5.Def_GroundTheory_FunctionField_ValuationAevalSubCoeffZeroLe
import Definitions.hex_54.hex_2e.Def_GroundTheory_FunctionField_Divisor
import Definitions.hex_8e.hex_c1.Def_GroundTheory_FunctionField_DivisorDegree
import Theorems.hex_2d.hex_d6.Thm_GroundTheory_FunctionField_Divisor_mul_mem_L

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.FunctionField
open Module Polynomial
variable {k K : Type*} [Field k] [Field K] [Algebra k K]
variable [IsFunctionField k K]
open GroundTheory.FunctionField.Divisor
namespace GroundTheory.FunctionField.Divisor
theorem _root_.solution (D : Divisor k K) {x : K} (hx : x ≠ 0) :
    finrank k (L (D + divisor x)) = finrank k (L D) := by
  have hD : (D + divisor x) + divisor x⁻¹ = D := by rw [divisor_inv]; abel
  apply le_antisymm
  · refine LinearMap.finrank_le_finrank_of_injective
      (f := (LinearMap.mulLeft k x).restrict fun z hz => mul_mem_L hx hz) ?_
    intro a b h
    exact Subtype.ext (mul_left_cancel₀ hx (congrArg Subtype.val h))
  · refine LinearMap.finrank_le_finrank_of_injective
      (f := (LinearMap.mulLeft k x⁻¹).restrict fun z hz =>
        mul_mem_L (inv_ne_zero hx) (hD.symm ▸ hz)) ?_
    intro a b h
    exact Subtype.ext (mul_left_cancel₀ (inv_ne_zero hx) (congrArg Subtype.val h))
end GroundTheory.FunctionField.Divisor
