-- Prove2me | solution 1 for LL_Gauss_upper_window_low.negative_bottom_gaussian_upper_window_low_inner
-- status  : ACCEPTED   (prove)
-- author  : @kmehltretter82
-- created : 2026-11-24T03:44:35.773015+00:00
-- url     : https://prove2.me/submissions/40269771-ffe6-458f-bd2a-7871a0a95258

import Mathlib.Analysis.MellinTransform
import Definitions.hex_06.hex_c1.Def_LL_Gauss_upper_window_low_e
import Definitions.hex_ef.hex_15.Def_LL_Gauss_upper_window_low_gaussianMellin
import Theorems.hex_84.hex_3b.Thm_GaussianMellinBound_small_delta
import Theorems.hex_2a.hex_24.Thm_GaussianMellinBound_large_delta

open Real LL_Gauss_upper_window_low

theorem solution (δ : ℝ) {t : ℝ}
    (hlo : -(19 / 16) ≤ t) (hhi : t ≤ -(9 / 8)) :
    ‖gaussianMellin δ ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ ≤
      (3 / 2) * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  have hlo' : -(23 / 16) ≤ t := by linarith
  have hhi' : t ≤ -1 := by linarith
  rcases le_total |δ| 1 with hδ | hδ
  · simpa only [gaussianMellin, e] using GaussianMellinBound.small_delta δ hδ hlo' hhi'
  · simpa only [gaussianMellin, e] using GaussianMellinBound.large_delta δ hδ hlo' hhi'
