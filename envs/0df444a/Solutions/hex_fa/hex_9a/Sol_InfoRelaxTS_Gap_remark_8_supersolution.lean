-- Prove2me | solution 1 for InfoRelaxTS.Gap.remark_8_supersolution
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T16:14:47.153162+00:00
-- url     : https://prove2.me/submissions/dff6e0ab-3d65-422a-abab-c6e3286329eb

import Mathlib
import Definitions.hex_85.hex_fe.Def_InfoRelaxTS_Gap_Setting
import Definitions.hex_db.hex_d4.Def_InfoRelaxTS_Gap_Desai

open MeasureTheory InfoRelaxTS.Gap

/-- Remark 8 (167): along any trajectory, a supersolution dominates the one-step look-ahead. -/
theorem solution {K : ℕ} (M : NEFModel K) (Vh : ℕ → (Fin K → ℝ × ℝ) → ℝ)
    (hV : IsSupersolution M Vh) (T : ℕ) (y : Fin K → ℝ × ℝ) (ω : Outcome K)
    (s : Fin T → Fin K) (t : ℕ) (ht : t < T) (a : Fin K) :
    (∫ r, r ∂predLaw M a (postBelief y ω (pullsUpTo s t) a)) +
        (∫ r, Vh (T - t - 1) (Function.update (postBelief y ω (pullsUpTo s t)) a
          (U (postBelief y ω (pullsUpTo s t) a) r)) ∂predLaw M a (postBelief y ω (pullsUpTo s t) a))
      ≤ Vh (T - t) (postBelief y ω (pullsUpTo s t)) := by
  have h := hV.2 (T - t - 1) (postBelief y ω (pullsUpTo s t)) a
  rwa [show T - t - 1 + 1 = T - t by omega] at h

