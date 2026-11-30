-- Prove2me | solution 1 for GlobalTheory.NatMultipleIntegral.exists_nat_mul_isIntegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:09:23.136342+00:00
-- url     : https://prove2.me/submissions/af2be97b-8fe9-4b8c-95ae-7cd4cbfc9004

import Mathlib
import Definitions.hex_d3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIsIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.NatMultipleIntegral
open NumberField
namespace GlobalTheory.NatMultipleIntegral
theorem _root_.solution (E : Type) [Field E] [NumberField E] (c : E) :
    ∃ n : ℕ, 0 < n ∧ IsIntegral ℤ ((n : E) * c) := by
  have h1 : IsAlgebraic ℚ c := Algebra.IsAlgebraic.isAlgebraic c
  have h2 : IsAlgebraic ℤ c := (IsFractionRing.isAlgebraic_iff ℤ ℚ E).mpr h1
  obtain ⟨y, hy, hint⟩ := h2.exists_integral_multiple
  refine ⟨y.natAbs, Int.natAbs_pos.mpr hy, ?_⟩
  rw [zsmul_eq_mul] at hint
  rcases Int.natAbs_eq y with h | h
  · have : ((y.natAbs : ℕ) : E) = (y : E) := by
      conv_rhs => rw [h]
      exact (Int.cast_natCast _).symm
    rw [this]; exact hint
  · have : ((y.natAbs : ℕ) : E) = -(y : E) := by
      conv_rhs => rw [h]
      rw [Int.cast_neg, neg_neg, Int.cast_natCast]
    rw [this, neg_mul]; exact hint.neg
end GlobalTheory.NatMultipleIntegral
