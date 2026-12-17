-- Prove2me | solution 1 for Sublemma.MO.mo_250339
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T23:58:56.516795+00:00
-- url     : https://prove2.me/submissions/f4c717e3-8868-4ddc-9581-f3325a188b5d

import Mathlib

set_option autoImplicit false

open Filter

/-- Eventually the ratios of successive terms are at most one half. -/
theorem solution : ∀ a b : ℝ, 1 < a → 1 < b →
    Summable (fun i : ℕ => a ^ i * (1 / b) ^ (2 ^ i)) := by
  intro a b ha hb
  let q : ℝ := 1 / b
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hq0 : 0 < q := one_div_pos.mpr hb0
  have hq1 : q < 1 := by
    dsimp [q]
    exact (div_lt_iff₀ hb0).2 (by simpa using hb)
  change Summable (fun i : ℕ => a ^ i * q ^ (2 ^ i))
  have small : Tendsto (fun n : ℕ => a * q ^ n) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).const_mul a
  have growth (k : ℕ) : k ≤ (2 : ℕ) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      have positive : 0 < (2 : ℕ) ^ k := by positivity
      omega
  apply summable_of_ratio_norm_eventually_le (r := (1 / 2 : ℝ)) (by norm_num)
  filter_upwards [small.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num)] with n hn
  have qn : q ^ (2 ^ n) ≤ q ^ n :=
    pow_le_pow_of_le_one hq0.le hq1.le (growth n)
  have bounded : a * q ^ (2 ^ n) ≤ 1 / 2 := (mul_le_mul_of_nonneg_left qn ha0.le).trans hn
  have nonnegative (k : ℕ) : 0 ≤ a ^ k * q ^ (2 ^ k) :=
    mul_nonneg (pow_nonneg ha0.le _) (pow_nonneg hq0.le _)
  rw [Real.norm_of_nonneg (nonnegative _), Real.norm_of_nonneg (nonnegative _)]
  rw [show (2 : ℕ) ^ (n + 1) = 2 ^ n + 2 ^ n by rw [pow_succ, Nat.mul_two],
    pow_succ a, pow_add]
  calc
    a ^ n * a * (q ^ (2 ^ n) * q ^ (2 ^ n)) =
        (a * q ^ (2 ^ n)) * (a ^ n * q ^ (2 ^ n)) := by ring
    _ ≤ 1 / 2 * (a ^ n * q ^ (2 ^ n)) := mul_le_mul_of_nonneg_right bounded (nonnegative n)
