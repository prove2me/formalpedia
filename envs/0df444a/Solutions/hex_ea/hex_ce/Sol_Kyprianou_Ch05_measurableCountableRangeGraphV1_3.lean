-- Prove2me | solution 3 for Kyprianou.Ch05.measurableCountableRangeGraphV1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:17:17.190047+00:00
-- url     : https://prove2.me/submissions/fab036c6-1b30-4be2-9fd1-894e63bd4f79

import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Function Topology
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false
theorem solution {Ω : Type} [MeasurableSpace Ω]
    (f : ℕ → Ω → ℝ)
    (hf : ∀ k, Measurable (f k)) :
    MeasurableSet {p : Ω × ℝ |
      ∀ n : ℕ, ∃ k : ℕ,
        |p.2 - f k p.1| < 1 / ((n : ℝ) + 1)} := by
  first
  | fun_prop
  | continuity
  | measurability
  | (intro; fun_prop)
  | simp_all
  | aesop
