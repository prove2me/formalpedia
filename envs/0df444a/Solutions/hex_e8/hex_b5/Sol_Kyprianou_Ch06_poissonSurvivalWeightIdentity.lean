-- Prove2me | solution 1 for Kyprianou.Ch06.poissonSurvivalWeightIdentity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T23:09:11.162301+00:00
-- url     : https://prove2.me/submissions/2fd2a320-ddd1-4df2-ae27-ce77fdeb7d30

import Mathlib.Probability.Distributions.Poisson.Basic
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (rho lambda t : ℝ) (hrho : 0 < rho ∧ rho ≤ 1)
    (hlambda : 0 < lambda) (ht : 0 ≤ t) (n : ℕ) :
    poissonMeasure (ENNReal.ofReal (lambda * rho * t)).toNNReal {n} *
      ENNReal.ofReal (Real.exp (-(lambda * (1-rho)) * t)) =
    poissonMeasure (ENNReal.ofReal (lambda * t)).toNNReal {n} *
      ENNReal.ofReal (rho ^ n) := by
  have h1 : 0 ≤ lambda * rho * t := mul_nonneg (mul_nonneg hlambda.le hrho.1.le) ht
  have h2 : 0 ≤ lambda * t := by positivity
  rw [poissonMeasure_singleton, poissonMeasure_singleton]
  simp only [ENNReal.coe_toNNReal_eq_toReal, ENNReal.toReal_ofReal h1,
    ENNReal.toReal_ofReal h2]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [show lambda * rho * t = lambda * t * rho by ring, mul_pow]
  rw [show -(lambda * (1-rho)) * t = -(lambda*t) - -(lambda*t*rho) by ring]
  rw [Real.exp_sub]
  field_simp [Real.exp_ne_zero]
