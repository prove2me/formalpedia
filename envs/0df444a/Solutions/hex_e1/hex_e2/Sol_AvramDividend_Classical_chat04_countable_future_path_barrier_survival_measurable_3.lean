-- Prove2me | solution 3 for AvramDividend.Classical.chat04_countable_future_path_barrier_survival_measurable
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:49:20.418105+00:00
-- url     : https://prove2.me/submissions/e3d74723-1b94-427b-8bc8-279d4b315d18

import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy

open MeasureTheory Set
open scoped NNReal ENNReal
theorem solution
    (τ : ℕ → ℝ≥0) (T : ℝ≥0)
    (lower upper : ℝ) :
    MeasurableSet
      {y : ℝ≥0 → ℝ | ∀ j : ℕ, τ j ≤ T →
        ¬ (y (τ j) < lower ∨ upper < y (τ j))} := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold lower; try unfold upper; first | fun_prop | continuity | measurability | simp_all | aesop)
