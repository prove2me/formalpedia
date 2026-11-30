-- Prove2me | solution 1 for FoundationsML.ModelSelection.cv_union_bound_weight
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T01:56:15.34053+00:00
-- url     : https://prove2.me/submissions/880c6022-c660-48ed-8353-31f9a3e9dc65

import Mathlib

theorem solution (n : ℕ) (hn : 0 < n) (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 ≤ ε) :
    Real.exp (-(2 * (n : ℝ) * (ε + Real.sqrt (Real.log k / n)) ^ 2)) ≤
      Real.exp (-(2 * (n : ℝ) * ε ^ 2)) / (k : ℝ) ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hlog : 0 ≤ Real.log k := Real.log_nonneg hk'
  have hq : 0 ≤ Real.log k / n := div_nonneg hlog hn'.le
  have hs := Real.sq_sqrt hq
  have hs0 := Real.sqrt_nonneg (Real.log k / n)
  have hsq : (k : ℝ) ^ 2 = Real.exp (2 * Real.log k) := by
    rw [show 2 * Real.log k = Real.log k + Real.log k by ring, Real.exp_add, Real.exp_log hk0]; ring
  rw [hsq, ← Real.exp_sub]
  apply Real.exp_le_exp.2
  have h1 : (n : ℝ) * (Real.log k / n) = Real.log k := by field_simp
  have h2 : 0 ≤ (n : ℝ) * (ε * Real.sqrt (Real.log k / n)) :=
    mul_nonneg hn'.le (mul_nonneg hε hs0)
  nlinarith [h1, h2, hs]
