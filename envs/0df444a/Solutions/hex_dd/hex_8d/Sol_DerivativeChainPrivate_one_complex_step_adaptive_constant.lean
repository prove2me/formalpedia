-- Prove2me | solution 1 for DerivativeChainPrivate.one_complex_step_adaptive_constant
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-11-29T04:10:44.35215+00:00
-- url     : https://prove2.me/submissions/74e11a8d-f293-48b6-9ca7-d30b8908fa4d

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
open scoped BigOperators
set_option autoImplicit false

theorem solution
    (σh σ1 σn : ℝ)
    (hσh : 0 ≤ σh) (hσ1 : 0 ≤ σ1) (hσn : 0 ≤ σn)
    (h1n : σ1 ≤ σn)
    (hcontr : σh ^ 2 ≤ σn ^ 2 / 2) :
    Real.sqrt (σn ^ 2 - σ1 ^ 2) + 2 * Real.sqrt 3 * (σ1 - σh) ≤
      (2 + Real.sqrt 2) * (Real.sqrt 13 - Real.sqrt 6) * (σn - σh) ∧
    (2 + Real.sqrt 2) * (Real.sqrt 13 - Real.sqrt 6) < 4 := by
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq6 : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hsq13 : (Real.sqrt 13) ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have h23 : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have hs2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs6_pos : (0 : ℝ) < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hs13_pos : (0 : ℝ) < Real.sqrt 13 := Real.sqrt_pos.mpr (by norm_num)
  have hC1_ge : Real.sqrt 13 ≤ (2 + Real.sqrt 2) * (Real.sqrt 13 - Real.sqrt 6) := by
    -- Equivalent to (2 + √2)√6 ≤ (1 + √2)√13
    have hsq : ((2 + Real.sqrt 2) * Real.sqrt 6) ^ 2 ≤ ((1 + Real.sqrt 2) * Real.sqrt 13) ^ 2 := by
      have hl : ((2 + Real.sqrt 2) * Real.sqrt 6) ^ 2 = 36 + 24 * Real.sqrt 2 := by
        nlinarith [hsq2, hsq6]
      have hr : ((1 + Real.sqrt 2) * Real.sqrt 13) ^ 2 = 39 + 26 * Real.sqrt 2 := by
        nlinarith [hsq2, hsq13]
      linarith
    have hlin : (2 + Real.sqrt 2) * Real.sqrt 6 ≤ (1 + Real.sqrt 2) * Real.sqrt 13 := by
      have ha : 0 ≤ (2 + Real.sqrt 2) * Real.sqrt 6 := by positivity
      have hb : 0 ≤ (1 + Real.sqrt 2) * Real.sqrt 13 := by positivity
      nlinarith
    linarith
  have hC1_lt4 : (2 + Real.sqrt 2) * (Real.sqrt 13 - Real.sqrt 6) < 4 := by
    -- Equivalent to √13 - √6 < 4 / (2 + √2) = 2 * (2 - √2) = 4 - 2√2
    -- i.e. √13 < 4 - 2√2 + √6; check numerically via exact squares:
    -- First √2 > 1.414 (since 1.414^2 = 1.999396 < 2), √2 < 1.415 (since 1.415^2 = 2.002225 > 2)
    -- √13 < 3.606 (3.606^2 = 13.003236 > 13), √6 > 2.449 (2.449^2 = 5.997601 < 6)
    have h2_hi : Real.sqrt 2 < 1.415 := by
      have : (Real.sqrt 2) ^ 2 < 1.415 ^ 2 := by rw [hsq2]; norm_num
      nlinarith
    have h13_hi : Real.sqrt 13 < 3.606 := by
      have : (Real.sqrt 13) ^ 2 < 3.606 ^ 2 := by rw [hsq13]; norm_num
      nlinarith
    have h6_lo : (2.449 : ℝ) < Real.sqrt 6 := by
      have : (2.449 : ℝ) ^ 2 < (Real.sqrt 6) ^ 2 := by rw [hsq6]; norm_num
      nlinarith
    nlinarith
  constructor
  · -- Cauchy-Schwarz: √(σn^2 - σ1^2) + 2√3 σ1 ≤ √13 σn
    have hcs : Real.sqrt (σn ^ 2 - σ1 ^ 2) + 2 * Real.sqrt 3 * σ1 ≤ Real.sqrt 13 * σn := by
      have hnn : 0 ≤ σn ^ 2 - σ1 ^ 2 := by nlinarith
      have hsq_diff : (Real.sqrt 13 * σn) ^ 2 -
          (Real.sqrt (σn ^ 2 - σ1 ^ 2) + 2 * Real.sqrt 3 * σ1) ^ 2 =
          (2 * Real.sqrt 3 * Real.sqrt (σn ^ 2 - σ1 ^ 2) - σ1) ^ 2 := by
        have hsqa : (Real.sqrt (σn ^ 2 - σ1 ^ 2)) ^ 2 = σn ^ 2 - σ1 ^ 2 := Real.sq_sqrt hnn
        nlinarith [hsq3, hsq13, hsqa]
      have hlhs_nn : 0 ≤ Real.sqrt (σn ^ 2 - σ1 ^ 2) + 2 * Real.sqrt 3 * σ1 := by positivity
      have hrhs_nn : 0 ≤ Real.sqrt 13 * σn := by positivity
      nlinarith [sq_nonneg (2 * Real.sqrt 3 * Real.sqrt (σn ^ 2 - σ1 ^ 2) - σ1)]
    have hσh_le : Real.sqrt 2 * σh ≤ σn := by
      have hsq : (Real.sqrt 2 * σh) ^ 2 ≤ σn ^ 2 := by
        rw [mul_pow, hsq2]; linarith
      nlinarith
    -- Linear interpolation in σh ∈ [0, σn / √2]
    set C1 : ℝ := (2 + Real.sqrt 2) * (Real.sqrt 13 - Real.sqrt 6)
    have hC1_ge_2s3 : 2 * Real.sqrt 3 ≤ C1 := by
      have h13_gt_12 : 2 * Real.sqrt 3 ≤ Real.sqrt 13 := by
        have : (2 * Real.sqrt 3) ^ 2 ≤ (Real.sqrt 13) ^ 2 := by rw [mul_pow, hsq3, hsq13]; norm_num
        nlinarith
      exact h13_gt_12.trans hC1_ge
    have hid : C1 * (σn - σh) - (Real.sqrt 13 * σn - 2 * Real.sqrt 3 * σh) =
        (C1 - Real.sqrt 13) * σn - (C1 - 2 * Real.sqrt 3) * σh := by ring
    -- Note (C1 - 2√3) = √2 * (C1 - √13)!!
    -- Check: (2 + √2)(√13 - √6) - √13 = (1 + √2)√13 - (2 + √2)√6
    -- Multiply by √2: (√2 + 2)√13 - (2√2 + 2)√6 = C1 - 2√3!
    have hratio : C1 - 2 * Real.sqrt 3 = Real.sqrt 2 * (C1 - Real.sqrt 13) := by
      dsimp [C1]
      nlinarith [hsq2, h23]
    have hnonneg : 0 ≤ (C1 - Real.sqrt 13) * σn - (C1 - 2 * Real.sqrt 3) * σh := by
      rw [hratio]
      have hfac : (C1 - Real.sqrt 13) * σn - Real.sqrt 2 * (C1 - Real.sqrt 13) * σh =
          (C1 - Real.sqrt 13) * (σn - Real.sqrt 2 * σh) := by ring
      rw [hfac]
      exact mul_nonneg (sub_nonneg.mpr hC1_ge) (sub_nonneg.mpr hσh_le)
    linarith
  · exact hC1_lt4

