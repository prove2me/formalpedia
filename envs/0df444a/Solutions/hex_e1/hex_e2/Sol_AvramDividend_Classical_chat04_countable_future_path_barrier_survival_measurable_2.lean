-- Prove2me | solution 2 for AvramDividend.Classical.chat04_countable_future_path_barrier_survival_measurable
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:01:42.550262+00:00
-- url     : https://prove2.me/submissions/2808ff06-14f6-4997-817c-108c3bff7440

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
  first | continuity | measurability | simp
