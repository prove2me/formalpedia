-- Prove2me | solution 2 for Kyprianou.Ch05.measurableCountableRangeGraphV1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:44:09.101258+00:00
-- url     : https://prove2.me/submissions/290dde0d-1a2b-4977-9567-89b597d22c6d

import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Function Topology
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false
theorem solution
    {Ω : Type} [MeasurableSpace Ω]
    (f : ℕ → Ω → ℝ)
    (hf : ∀ k, Measurable (f k)) :
    MeasurableSet {p : Ω × ℝ |
      ∀ n : ℕ, ∃ k : ℕ,
        |p.2 - f k p.1| < 1 / ((n : ℝ) + 1)} := by 
  first | fun_prop | measurability | exact measurable_const | exact measurable_id | exact aemeasurable_const
