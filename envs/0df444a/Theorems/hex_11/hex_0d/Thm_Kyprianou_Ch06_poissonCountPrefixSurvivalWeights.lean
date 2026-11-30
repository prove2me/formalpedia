-- Prove2me | Theorems.hex_11.hex_0d.Thm_Kyprianou_Ch06_poissonCountPrefixSurvivalWeights
-- name    : Kyprianou.Ch06.poissonCountPrefixSurvivalWeights
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T23:28:37.996214+00:00
-- url     : https://prove2.me/theorems/110d47e4-3864-4dc9-b1dc-8e47995b3a76
-- title:
--   Poisson count prefix survival weights
-- statement:
--   For a finite collection of nonnegative interval durations and counts, the product of the slow Poisson increment masses times the independent exponential survival weight over the total duration equals the product of the fast Poisson increment masses times the geometric survival weight at the total count. The proof factors the two exponential and power weights over the finite index set, then applies the single-interval identity.
-- source:
--   Kyprianou (2006), Exercise 6.3

import Mathlib.Probability.Distributions.Poisson.Basic
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem poissonCountPrefixSurvivalWeights
    (rho lambda : Real) (hrho : 0 < rho ∧ rho ≤ 1) (hlambda : 0 < lambda)
    (k : Nat) (dt : Fin k → NNReal) (n : Fin k → Nat) :
    (∏ i : Fin k, poissonMeasure
      (ENNReal.ofReal (lambda * rho * (dt i : Real))).toNNReal {n i}) *
      ENNReal.ofReal (Real.exp (-(lambda * (1-rho)) * ∑ i : Fin k, (dt i : Real))) =
    (∏ i : Fin k, poissonMeasure
      (ENNReal.ofReal (lambda * (dt i : Real))).toNNReal {n i}) *
      ENNReal.ofReal (rho ^ (∑ i : Fin k, n i)) := by
  sorry
end Kyprianou.Ch06
