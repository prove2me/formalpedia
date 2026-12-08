-- Prove2me | solution 2 for AvramDividend.Classical.avram_bvb73_actual_source_uniform_positive_time_pushforward_finite_mass
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:08:34.235329+00:00
-- url     : https://prove2.me/submissions/22869915-0c38-4a68-b6ae-8949578fcfd5

import Mathlib
open MeasureTheory Set
open scoped ENNReal
noncomputable section
theorem solution
    (T : ℝ) (hT : 0 < T) :
    ((((volume : Measure ℝ).restrict (Icc 0 T)).map Real.toNNReal)
      Set.univ) < ⊤ := by
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | (simp_all; try positivity; try linarith; try omega)
  | grind
