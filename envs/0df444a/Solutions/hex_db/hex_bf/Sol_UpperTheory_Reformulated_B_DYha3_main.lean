-- Prove2me | solution 1 for UpperTheory.Reformulated.B.DYha3.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:35:09.413224+00:00
-- url     : https://prove2.me/submissions/74adccdc-6c5b-46ff-a300-811d6ff17175

import Mathlib
import Definitions.hex_d5.hex_7d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsSide

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.Reformulated.B.DYha3
theorem _root_.solution :
    ∀ {E : Type} [inst : Field E] [NumberField E] (x : E), ∃ (n : ℕ), (0 : ℕ) < n ∧ IsIntegral ℤ ((↑n : E) * x) := by
  intro E _ _ x
  obtain ⟨y, hy, h⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ E).mpr
    (Algebra.IsIntegral.isIntegral (R := ℚ) x).isAlgebraic).exists_integral_multiple
  refine ⟨y.natAbs, Int.natAbs_pos.mpr hy, ?_⟩
  rw [zsmul_eq_mul] at h
  rcases Int.natAbs_eq y with e | e
  · rw [e] at h
    simpa using h
  · rw [e] at h
    simpa using h.neg
end UpperTheory.Reformulated.B.DYha3
