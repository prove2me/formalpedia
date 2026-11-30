-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.ratio_separation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:33:11.57715+00:00
-- url     : https://prove2.me/submissions/e3ec9d96-def3-4300-8f3a-475d0d3b6985

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic

theorem solution (n : ℕ) (a c : ℤ) (b d : ℕ) (hb : 1 ≤ b) (hbn : b ≤ n - 1)
    (hd : 1 ≤ d) (hdn : d ≤ n - 1) (hne : (a : ℝ) / b ≠ (c : ℝ) / d) :
    1 / ((n : ℝ) - 1) ^ 2 ≤ |(a : ℝ) / b - (c : ℝ) / d| := by
  have hn : 2 ≤ n := by omega
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hb' : (b : ℝ) ≤ (n : ℝ) - 1 := by
    have : b + 1 ≤ n := by omega
    have : ((b + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast this
    push_cast at this; linarith
  have hd' : (d : ℝ) ≤ (n : ℝ) - 1 := by
    have : d + 1 ≤ n := by omega
    have : ((d + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast this
    push_cast at this; linarith
  have key : (a : ℝ) / b - (c : ℝ) / d = ((a * d - c * b : ℤ) : ℝ) / ((b : ℝ) * d) := by
    push_cast; field_simp
  have hz : a * d - c * b ≠ 0 := by
    intro h
    apply hne
    rw [div_eq_div_iff hbR.ne' hdR.ne']
    have : ((a * d - c * b : ℤ) : ℝ) = 0 := by exact_mod_cast h
    push_cast at this; linarith
  have h1 : (1 : ℝ) ≤ |((a * d - c * b : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hz
  have hbd : (b : ℝ) * d ≤ ((n : ℝ) - 1) ^ 2 := by
    rw [sq]; exact mul_le_mul hb' hd' hdR.le (by linarith)
  have hpos : (0 : ℝ) < (b : ℝ) * d := mul_pos hbR hdR
  rw [key, abs_div, abs_of_pos hpos]
  calc 1 / ((n : ℝ) - 1) ^ 2 ≤ 1 / ((b : ℝ) * d) := one_div_le_one_div_of_le hpos hbd
    _ ≤ |((a * d - c * b : ℤ) : ℝ)| / ((b : ℝ) * d) := div_le_div_of_nonneg_right h1 hpos.le
