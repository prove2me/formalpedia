-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Arb.last_threshold_attains
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:23:42.777191+00:00
-- url     : https://prove2.me/submissions/432e80f2-42df-49fd-b3a8-cf87567aadac

import Mathlib.Data.Real.Basic
import Mathlib.Tactic

set_option autoImplicit false

theorem solution (n : ℕ) (hn : 2 ≤ n) (a c : ℤ) (b d : ℕ) (hb : 1 ≤ b) (hbn : b ≤ n - 1)
    (hd : 1 ≤ d) (hdn : d ≤ n - 1) (hle : (a : ℝ) / b ≤ (c : ℝ) / d)
    (hgt : (c : ℝ) / d - 1 / (2 * (n : ℝ) ^ 2) < (a : ℝ) / b) :
    (a : ℝ) / b = (c : ℝ) / d := by
  have hb0 : (0:ℝ) < b := by exact_mod_cast hb
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  by_contra hne
  have hlt : (a : ℝ) / b < (c : ℝ) / d := lt_of_le_of_ne hle hne
  -- integer numerator of the difference is ≥ 1
  have hint : (1 : ℤ) ≤ c * b - a * d := by
    have h : (a : ℝ) * d < (c : ℝ) * b := by
      rw [div_lt_div_iff₀ hb0 hd0] at hlt; linarith
    have : (a * d : ℤ) < c * b := by exact_mod_cast h
    omega
  have hintR : (1 : ℝ) ≤ (c : ℝ) * b - a * d := by exact_mod_cast hint
  have hdiff : (c : ℝ) / d - (a : ℝ) / b = ((c : ℝ) * b - a * d) / (b * d) := by
    field_simp
  have hbd : (b : ℝ) * d ≤ ((n : ℝ) - 1) ^ 2 := by
    have h1 : (b : ℝ) ≤ (n : ℝ) - 1 := by
      have : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      rw [← this]; exact_mod_cast hbn
    have h2 : (d : ℝ) ≤ (n : ℝ) - 1 := by
      have : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      rw [← this]; exact_mod_cast hdn
    rw [sq]; exact mul_le_mul h1 h2 hd0.le (by linarith)
  have hbdpos : (0:ℝ) < b * d := mul_pos hb0 hd0
  have hge : 1 / (b * d : ℝ) ≤ (c : ℝ) / d - (a : ℝ) / b := by
    rw [hdiff]; exact div_le_div_of_nonneg_right hintR hbdpos.le
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hsmall : 1 / (2 * (n : ℝ) ^ 2) < 1 / (b * d : ℝ) := by
    apply one_div_lt_one_div_of_lt hbdpos
    nlinarith
  linarith
