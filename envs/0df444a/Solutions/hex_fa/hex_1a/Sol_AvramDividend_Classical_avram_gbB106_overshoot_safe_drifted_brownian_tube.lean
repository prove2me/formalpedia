-- Prove2me | solution 1 for AvramDividend.Classical.avram_gbB106_overshoot_safe_drifted_brownian_tube
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-17T17:10:38.309091+00:00
-- url     : https://prove2.me/submissions/76d3db34-a4a7-4ab9-bec9-ef86e6416ad9

import Mathlib
import Definitions.hex_f8.hex_28.Def_GlynnSTS_NoAttain_Setting
import Theorems.hex_1f.hex_08.Thm_GlynnSTS_NoAttain_small_ball_positive
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory ProbabilityTheory
noncomputable section
/-- The short Brownian tube extends past the stopped horizon to the last grid endpoint. -/
theorem solution {Ω : Type*} [MeasurableSpace Ω]
  (P : Measure Ω) [IsProbabilityMeasure P]
  (B : Ω → C(unitInterval, ℝ))
  (hB : GlynnSTS.Limit.IsStdBMC P B)
  (t : unitInterval) (ht : (t : ℝ) = (17 / 16000 : ℝ)) :
  0 < P {ω | ∀ s : unitInterval, s ≤ t →
    |B ω s + 2 * (s : ℝ)| < (1 / 400 : ℝ)} := by
  have hSmall := GlynnSTS.NoAttain.small_ball_positive P B hB t
    (1 / 8000 : ℝ) (0 : ℝ) (by norm_num)
  have hSub :
      {ω | |B ω t - (0 : ℝ)| < (1 / 8000 : ℝ) ∧
        ∀ s : unitInterval, s ≤ t → |B ω s| < 2 * (1 / 8000 : ℝ)} ⊆
      {ω | ∀ s : unitInterval, s ≤ t →
        |B ω s + 2 * (s : ℝ)| < (1 / 400 : ℝ)} := by
    intro ω hω s hs
    have hBsmall := hω.2 s hs
    have hsle : (s : ℝ) ≤ (17 / 16000 : ℝ) := by
      have hst : (s : ℝ) ≤ (t : ℝ) := hs
      linarith
    have hpos : 0 ≤ 2 * (s : ℝ) :=
      mul_nonneg (by norm_num) s.property.1
    have hTri := abs_add_le (B ω s) (2 * (s : ℝ))
    rw [abs_of_nonneg hpos] at hTri
    nlinarith
  exact lt_of_lt_of_le hSmall (measure_mono hSub)
