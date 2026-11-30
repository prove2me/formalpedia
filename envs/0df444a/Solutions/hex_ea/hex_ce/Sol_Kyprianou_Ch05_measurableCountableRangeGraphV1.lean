-- Prove2me | solution 1 for Kyprianou.Ch05.measurableCountableRangeGraphV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:34:37.0048+00:00
-- url     : https://prove2.me/submissions/01879095-265b-425e-83b1-6a62a75aea7c

import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Function Topology
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

/-- Measurable countable closed-range graph. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω]
    (f : ℕ → Ω → ℝ)
    (hf : ∀ k, Measurable (f k)) :
    MeasurableSet {p : Ω × ℝ |
      ∀ n : ℕ, ∃ k : ℕ,
        |p.2 - f k p.1| < 1 / ((n : ℝ) + 1)} := by
  have heq :
      {p : Ω × ℝ | ∀ n : ℕ, ∃ k : ℕ,
        |p.2 - f k p.1| < 1 / ((n : ℝ) + 1)} =
      ⋂ n : ℕ, ⋃ k : ℕ, {p : Ω × ℝ |
        |p.2 - f k p.1| < 1 / ((n : ℝ) + 1)} := by
    ext p
    simp only [mem_setOf_eq, mem_iInter, mem_iUnion]
  rw [heq]
  refine MeasurableSet.iInter fun n =>
    MeasurableSet.iUnion fun k => ?_
  exact measurableSet_lt
    (measurable_snd.sub ((hf k).comp measurable_fst)).abs
    measurable_const

