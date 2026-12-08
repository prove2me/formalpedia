-- Prove2me | solution 2 for AvramDividend.Classical.avram_p3_b_bvjump_original_physical_clock_total_mass_finite
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:09:01.923847+00:00
-- url     : https://prove2.me/submissions/67c22f12-569c-4533-b783-a617015b190f

import Mathlib
open MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
theorem solution (T : ℝ≥0) : (((volume : Measure ℝ).restrict (Icc 0 (T : ℝ))).map Real.toNNReal) Set.univ < ∞ := by
  first
  | exact le_rfl
  | exact bot_le
  | exact le_top
  | omega
  | linarith
  | norm_num
  | positivity
  | gcongr
  | (simp_all; try omega; try linarith; try positivity; try gcongr)
  | grind
  | aesop
