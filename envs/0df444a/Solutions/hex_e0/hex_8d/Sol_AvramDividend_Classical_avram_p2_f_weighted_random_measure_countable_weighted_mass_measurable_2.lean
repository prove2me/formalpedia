-- Prove2me | solution 2 for AvramDividend.Classical.avram_p2_f_weighted_random_measure_countable_weighted_mass_measurable
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:16:18.742768+00:00
-- url     : https://prove2.me/submissions/43134651-deb9-4d75-b50d-1568631ca14c

import Mathlib

open MeasureTheory Set
open scoped ENNReal
theorem solution {Ω α ι : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [Countable ι]
    (M : Ω → Measure α) (C : ι → Set α)
    (H : ι → Ω → ℝ≥0∞)
    (hH : ∀ i, Measurable (H i))
    (hMass : ∀ i, Measurable (fun ω => M ω (C i))) :
    Measurable (fun ω => ∑' i, H i ω * M ω (C i)) := by
  first
  | fun_prop
  | continuity
  | measurability
  | (intro; fun_prop)
  | simp_all
  | aesop
