-- Prove2me | solution 1 for FoundationsML.MultiClass.decision_tree_leaf_loss_splitting_criteria
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:04:37.477148+00:00
-- url     : https://prove2.me/submissions/361217b1-42e3-4629-b980-430fad67dd10

import Mathlib

theorem solution (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    (∀ f : ℝ, p * Real.log (1 + Real.exp (-2 * ((1 / 2) * Real.log (p / q)))) +
        q * Real.log (1 + Real.exp (2 * ((1 / 2) * Real.log (p / q)))) ≤
      p * Real.log (1 + Real.exp (-2 * f)) + q * Real.log (1 + Real.exp (2 * f))) ∧
    p * Real.log (1 + Real.exp (-2 * ((1 / 2) * Real.log (p / q)))) +
        q * Real.log (1 + Real.exp (2 * ((1 / 2) * Real.log (p / q)))) =
      p * Real.log ((q + p) / p) + q * Real.log ((q + p) / q) ∧
    (∀ f : ℝ, 4 * p * q / (p + q) ≤ p * (1 - f) ^ 2 + q * (1 + f) ^ 2) ∧
    p * (1 - (p - q) / (p + q)) ^ 2 + q * (1 + (p - q) / (p + q)) ^ 2 = 4 * p * q / (p + q) ∧
    (∀ f : ℝ, 2 * Real.sqrt (p * q) ≤ p * Real.exp (-f) + q * Real.exp f) ∧
    p * Real.exp (-((1 / 2) * Real.log (p / q))) + q * Real.exp ((1 / 2) * Real.log (p / q)) =
      2 * Real.sqrt (p * q) := by
  have hpq : 0 < p + q := by linarith
  -- values of the exponentials at f* = ½ log(p/q)
  set fs := (1 / 2) * Real.log (p / q) with hfs
  have e2 : Real.exp (2 * fs) = p / q := by
    rw [hfs, show 2 * ((1 / 2) * Real.log (p / q)) = Real.log (p / q) by ring,
      Real.exp_log (div_pos hp hq)]
  have em2 : Real.exp (-2 * fs) = q / p := by
    rw [show -2 * fs = -(2 * fs) by ring, Real.exp_neg, e2, inv_div]
  have hval : p * Real.log (1 + Real.exp (-2 * fs)) + q * Real.log (1 + Real.exp (2 * fs)) =
      p * Real.log ((q + p) / p) + q * Real.log ((q + p) / q) := by
    have a1 : 1 + q / p = (q + p) / p := by field_simp; try ring
    have a2 : 1 + p / q = (q + p) / q := by field_simp; try ring
    rw [em2, e2, a1, a2]
  refine ⟨?_, hval, ?_, ?_, ?_, ?_⟩
  · intro f
    rw [hval]
    set a := Real.exp (2 * f) with ha
    have hapos : 0 < a := Real.exp_pos _
    have ham : Real.exp (-2 * f) = 1 / a := by
      rw [ha, show -2 * f = -(2 * f) by ring, Real.exp_neg, one_div]
    rw [ham]
    -- Gibbs: p log(P/S) + q log(Q/T) ≥ 0 with S = a/(1+a), T = 1/(1+a)
    have k1 := Real.one_sub_inv_le_log_of_pos
      (show 0 < (p / (p + q)) / (a / (1 + a)) by positivity)
    have k2 := Real.one_sub_inv_le_log_of_pos
      (show 0 < (q / (p + q)) / (1 / (1 + a)) by positivity)
    have l1 : Real.log (1 + 1 / a) - Real.log ((q + p) / p) =
        Real.log ((p / (p + q)) / (a / (1 + a))) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      congr 1; field_simp; ring
    have l2 : Real.log (1 + a) - Real.log ((q + p) / q) =
        Real.log ((q / (p + q)) / (1 / (1 + a))) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      congr 1; field_simp; ring
    have i1 : ((p / (p + q)) / (a / (1 + a)))⁻¹ = a * (p + q) / (p * (1 + a)) := by
      field_simp
    have i2 : ((q / (p + q)) / (1 / (1 + a)))⁻¹ = (p + q) / (q * (1 + a)) := by
      field_simp
    rw [i1] at k1; rw [i2] at k2
    have s1 : p * (1 - a * (p + q) / (p * (1 + a))) + q * (1 - (p + q) / (q * (1 + a))) = 0 := by
      field_simp; ring
    have m1 := mul_le_mul_of_nonneg_left k1 hp.le
    have m2 := mul_le_mul_of_nonneg_left k2 hq.le
    nlinarith [l1, l2]
  · intro f
    have key : p * (1 - f) ^ 2 + q * (1 + f) ^ 2 - 4 * p * q / (p + q) =
        (p + q) * (f - (p - q) / (p + q)) ^ 2 := by field_simp; ring
    nlinarith [sq_nonneg (f - (p - q) / (p + q))]
  · field_simp; ring
  · intro f
    have hA := Real.exp_pos (-f)
    have hB := Real.exp_pos f
    have hAB : Real.exp (-f) * Real.exp f = 1 := by rw [← Real.exp_add]; simp
    have : Real.sqrt (p * q) ≤ (p * Real.exp (-f) + q * Real.exp f) / 2 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      nlinarith [sq_nonneg (p * Real.exp (-f) - q * Real.exp f)]
    linarith
  · have h1 : Real.exp fs = Real.sqrt (p / q) := by
      rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (div_pos hp hq).le (Real.exp_pos _).le,
        ← Real.exp_add, ← two_mul, e2]
    have h2 : Real.exp (-fs) = Real.sqrt (q / p) := by
      rw [Real.exp_neg, h1, ← Real.sqrt_inv, inv_div]
    rw [h1, h2, Real.sqrt_div' _ hp.le, Real.sqrt_div' _ hq.le, Real.sqrt_mul hp.le]
    have s1 := Real.sqrt_pos.2 hp
    have s2 := Real.sqrt_pos.2 hq
    field_simp
    rw [Real.sq_sqrt hp.le, Real.sq_sqrt hq.le]
    ring
