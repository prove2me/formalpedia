-- Prove2me | solution 1 for GlobalTheory.TriDiagFrames.ultra
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:21:05.582889+00:00
-- url     : https://prove2.me/submissions/d39f43c1-bc11-4888-99be-f2a3ea532a78

import Mathlib
import Definitions.hex_91.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockTriangularIntegralGramUnitDet

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open GlobalTheory.TriDiagFrames
variable {K : Type} [Field K]
namespace GlobalTheory.TriDiagFrames
theorem _root_.solution (w : AbsoluteValue K ℝ) (O : ValuationSubring K) (hO : ∀ x, x ∈ O ↔ w x ≤ 1)
    (a b : K) : w (a + b) ≤ max (w a) (w b) := by
  have key : ∀ a b : K, w a ≤ w b → w (a + b) ≤ w b := by
    intro a b h
    by_cases hb : b = 0
    · subst hb
      have ha : a = 0 := w.eq_zero.1 (le_antisymm (by simpa using h) (w.nonneg a))
      simp [ha]
    · have hwb : 0 < w b := w.pos hb
      have h1 : w (a / b) ≤ 1 := by
        rw [map_div₀]; exact (div_le_one hwb).2 h
      have h2 : (1 + a / b) ∈ O := add_mem (one_mem O) ((hO _).2 h1)
      have h3 : w (1 + a / b) ≤ 1 := (hO _).1 h2
      have h4 : a + b = b * (1 + a / b) := by field_simp; ring
      rw [h4, map_mul]
      calc w b * w (1 + a / b) ≤ w b * 1 := mul_le_mul_of_nonneg_left h3 (w.nonneg b)
        _ = w b := mul_one _
  rcases le_total (w a) (w b) with h | h
  · exact (key a b h).trans (le_max_right _ _)
  · rw [add_comm]; exact (key b a h).trans (le_max_left _ _)
end GlobalTheory.TriDiagFrames
