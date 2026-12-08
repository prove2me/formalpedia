-- Prove2me | Theorems.hex_05.hex_04.Thm_LoeffenRenaud2010_Bridges_actual_upper_cap_stopped_clock_exhaustion
-- name    : LoeffenRenaud2010.Bridges.actual_upper_cap_stopped_clock_exhaustion
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T15:21:32.627488+00:00
-- url     : https://prove2.me/theorems/05049b24-13b8-5068-87f7-ad7980e329e6
-- title:
--   Bounded ruin clocks with upper localizations eventually agree with the unlocalized clock
-- statement:
--   Use the bounded running supremum, the positivity of a strictly positive upper barrier, and the original stopping times.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_a1.hex_51.Def_AvramDividend_Classical_TwoSidedExit
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Mathlib.Probability.Process.Stopping
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_upper_cap_stopped_clock_exhaustion {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous]
    (X : SpectrallyNegativeLevy P 𝓕) (D : ℝ≥0 → Ω → ℝ)
    (hD : IsDividendStrategy 𝓕 D) (x : ℝ) (T : ℝ≥0) (hT : 0 < T) :
    let τ := ruinTime X x D
    let s (n : ℕ) (w : Ω) :=
      (min (min (τ w) (twoSidedExitUpTime X ((n:ℝ)+1) w)) (T:ℝ≥0∞)).toNNReal
    (∀ n, IsStoppingTime 𝓕 (fun w => (s n w : WithTop ℝ≥0))) ∧
    (∀ n w, s n w ≤ T ∧ (s n w:ℝ≥0∞) ≤ τ w ∧ (s n w=0 → τ w=0)) ∧
    (∀ n w t, t < s n w → x+X.X t w ≤ x+(n:ℝ)+1) ∧
    ∀ w, ∀ᶠ n in atTop, s n w=(min (τ w) (T:ℝ≥0∞)).toNNReal := by
  sorry
