-- Prove2me | solution 2 for AvramDividend.Classical.avram_wave7_01_arbitrary_borel_path_grid_first_hit_product_measurable
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:09:43.927488+00:00
-- url     : https://prove2.me/submissions/b59b1006-e97d-4a93-8a4b-49a6402a0507

import Mathlib

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
attribute [local instance] Classical.propDecidable
theorem solution
    (B : Set ℝ) (hB : MeasurableSet B)
    (grid : ℕ → ℝ≥0) (s : ℝ≥0) :
    Measurable (fun Y : ℝ≥0 → ℝ =>
      (⨅ n : ℕ,
        {Y : ℝ≥0 → ℝ | s < grid n ∧ Y (grid n) ∈ B}.piecewise
          (fun _ => (grid n : ℝ≥0∞)) (fun _ => ⊤) Y).toNNReal) := by
  first
  | fun_prop
  | continuity
  | measurability
  | (intro; fun_prop)
  | simp_all
  | aesop
