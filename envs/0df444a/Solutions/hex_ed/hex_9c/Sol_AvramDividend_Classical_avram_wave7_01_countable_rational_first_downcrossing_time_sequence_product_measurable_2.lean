-- Prove2me | solution 2 for AvramDividend.Classical.avram_wave7_01_countable_rational_first_downcrossing_time_sequence_product_measurable
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:09:29.238721+00:00
-- url     : https://prove2.me/submissions/884461fc-555b-4eb4-b252-406cc9f94718

import Mathlib

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
attribute [local instance] Classical.propDecidable
theorem solution
    (grid : ℕ → ℝ≥0) (pairs : ℕ → ℕ × ℚ) :
    Measurable (fun Y : ℝ≥0 → ℝ => fun k : ℕ =>
      (⨅ n : ℕ,
        {Z : ℝ≥0 → ℝ |
          grid (pairs k).1 < grid n ∧
          Z (grid n) < ((pairs k).2 : ℝ)}.piecewise
          (fun _ => (grid n : ℝ≥0∞)) (fun _ => ⊤) Y).toNNReal) := by
  first
  | fun_prop
  | continuity
  | measurability
  | (intro; fun_prop)
  | simp_all
  | aesop
