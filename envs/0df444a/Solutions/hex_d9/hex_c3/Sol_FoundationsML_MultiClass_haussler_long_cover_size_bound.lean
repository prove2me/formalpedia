-- Prove2me | solution 1 for FoundationsML.MultiClass.haussler_long_cover_size_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:56:48.051079+00:00
-- url     : https://prove2.me/submissions/72abe057-4f8a-4614-bdc2-ce29139ec8ee

import Mathlib

open Finset in
theorem solution (m d : ℕ) (hd : 1 ≤ d) (hdm : d ≤ m) (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    ∑ i ∈ range (d + 1), (m.choose i : ℝ) * (1 / θ) ^ i ≤
      (Real.exp 1 * m / (θ * d)) ^ d := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hmR : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le hd hdm)
  set r : ℝ := d / m with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := by rw [hr, div_le_one hmR]; exact_mod_cast hdm
  have hterm : ∀ i ∈ range (d + 1), (m.choose i : ℝ) * (1 / θ) ^ i * (θ ^ d * r ^ d) ≤
      (m.choose i : ℝ) * r ^ i := by
    intro i hi
    have hid : i ≤ d := Nat.lt_succ_iff.1 (mem_range.1 hi)
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have h1 : (1 / θ) ^ i * θ ^ d = θ ^ (d - i) := by
      rw [← Nat.add_sub_cancel' hid, pow_add, Nat.add_sub_cancel_left, one_div, inv_pow,
        ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hθ0.ne'), one_mul]
    rw [← mul_assoc, h1]
    calc θ ^ (d - i) * r ^ d ≤ 1 * r ^ d :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ hθ0.le hθ1) (pow_nonneg hr0.le _)
      _ = r ^ d := one_mul _
      _ ≤ r ^ i := pow_le_pow_of_le_one hr0.le hr1 hid
  have hbin : ∑ i ∈ range (d + 1), (m.choose i : ℝ) * r ^ i ≤ Real.exp d := by
    calc ∑ i ∈ range (d + 1), (m.choose i : ℝ) * r ^ i
        ≤ ∑ i ∈ range (m + 1), (m.choose i : ℝ) * r ^ i :=
          sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
            fun i _ _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0.le _)
      _ = (r + 1) ^ m := by
          rw [add_pow]; refine sum_congr rfl fun i _ => by rw [one_pow, mul_one, mul_comm]
      _ ≤ Real.exp r ^ m := by
          apply pow_le_pow_left₀ (by linarith)
          linarith [Real.add_one_le_exp r]
      _ = Real.exp d := by
          rw [← Real.exp_nat_mul]; congr 1; rw [hr]; field_simp
  have hpos : 0 < θ ^ d * r ^ d := by positivity
  have hmain : (∑ i ∈ range (d + 1), (m.choose i : ℝ) * (1 / θ) ^ i) * (θ ^ d * r ^ d) ≤
      Real.exp d := by
    rw [sum_mul]; exact (sum_le_sum hterm).trans hbin
  rw [← le_div_iff₀ hpos] at hmain
  refine hmain.trans (le_of_eq ?_)
  have he : Real.exp 1 * m / (θ * d) = Real.exp 1 / (θ * r) := by
    rw [hr]; field_simp
  rw [he, div_pow (Real.exp 1), mul_pow θ r, Real.exp_one_pow]
