-- Prove2me | solution 1 for sqrt_log3_plus_sqrt_pi_div_2_lt_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:33:47.243614+00:00
-- url     : https://prove2.me/submissions/a5e34e4a-d380-489f-9bad-8009ef77f5f9

import Mathlib
import Definitions.hex_5b.hex_56.Def_SLT_LeastSquares_LinearRegression_IntegralBounds

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
theorem _root_.solution :
    Real.sqrt (Real.log 3) + Real.sqrt Real.pi / 2 < 2 := by
  -- √(log 3) ≈ 1.048, √π/2 ≈ 0.886, sum ≈ 1.934 < 2
  -- We prove: log 3 < 1.1, so √(log 3) < √1.1 < 1.05
  -- And: π < 3.15, so √π < √3.15 < 1.78, so √π/2 < 0.89
  -- Total: 1.05 + 0.89 = 1.94 < 2
  have hlog3_lt : Real.log 3 < 1.1 := by
    -- We show exp 1.1 > 3, hence log 3 < 1.1
    -- exp 1.1 ≈ 3.0041... > 3
    -- Numerical verification: exp 1.1 = e^1.1 ≈ 3.00417
    have hexp_gt : Real.exp 1.1 > 3 := by
      -- exp 1 > 2.718281 (from exp_one_gt_d9)
      have h1 : Real.exp 1 > 2.718281 := by
        have := Real.exp_one_gt_d9
        linarith
      -- exp 0.1 > 1.105 (from exp x ≥ 1 + x + x²/2)
      -- Use quadratic lower bound: exp x ≥ 1 + x + x²/2 for x ≥ 0
      have h01 : Real.exp 0.1 ≥ 1.105 := by
        have hquad := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.1)
        linarith
      -- exp 1 > 2.718281 (strict) and exp 0.1 ≥ 1.105 (non-strict)
      -- Since exp 1 > 2.718281 > 0 and exp 0.1 ≥ 1.105 > 0,
      -- we get exp 1 * exp 0.1 > 2.718281 * 1.105 > 3
      calc Real.exp 1.1 = Real.exp (1 + 0.1) := by ring_nf
        _ = Real.exp 1 * Real.exp 0.1 := Real.exp_add 1 0.1
        _ > 2.718281 * 1.105 := by
          nlinarith [Real.exp_one_gt_d9, Real.exp_pos 0.1]
        _ > 3 := by norm_num
    have h : Real.log 3 < Real.log (Real.exp 1.1) := by
      apply Real.log_lt_log (by norm_num : (0 : ℝ) < 3) hexp_gt
    simp only [Real.log_exp] at h
    exact h
  have hsqrt_log3 : Real.sqrt (Real.log 3) < 1.05 := by
    have hlog3_nonneg : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)
    have h1 : Real.log 3 < 1.05 ^ 2 := by
      calc Real.log 3 < 1.1 := hlog3_lt
        _ < 1.1025 := by norm_num
        _ = 1.05 ^ 2 := by norm_num
    have h2 := Real.sqrt_lt_sqrt hlog3_nonneg h1
    simp only [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.05)] at h2
    exact h2
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hsqrt_pi : Real.sqrt Real.pi < 1.78 := by
    have hpi_nonneg : 0 ≤ Real.pi := le_of_lt Real.pi_pos
    have h1 : Real.pi < 1.78 ^ 2 := by
      calc Real.pi < 3.15 := hpi_lt
        _ < 3.1684 := by norm_num
        _ = 1.78 ^ 2 := by norm_num
    have h2 := Real.sqrt_lt_sqrt hpi_nonneg h1
    simp only [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.78)] at h2
    exact h2
  calc Real.sqrt (Real.log 3) + Real.sqrt Real.pi / 2
      < 1.05 + 1.78 / 2 := by linarith
      _ = 1.05 + 0.89 := by norm_num
      _ = 1.94 := by norm_num
      _ < 2 := by norm_num
