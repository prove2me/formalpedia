-- Prove2me | solution 2 for LefebvreLemmas.comb_catalan_eq_choose_sub_choose
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:31:49.907689+00:00
-- url     : https://prove2.me/submissions/37601790-e71c-449c-b777-95bd77239e7d

import Mathlib

set_option autoImplicit false

theorem solution (n : ℕ) :
    catalan n = (2 * n).choose n - (2 * n).choose (n + 1) := by
  have h1 : (n + 1) * catalan n = (2 * n).choose n := by
    rw [succ_mul_catalan_eq_centralBinom, Nat.centralBinom_eq_two_mul_choose]
  have h2 : (2 * n).choose (n + 1) * (n + 1) = (2 * n).choose n * n := by
    rw [Nat.choose_succ_right_eq]
    congr 1
    omega
  have hle : (2 * n).choose (n + 1) ≤ (2 * n).choose n := by
    have : (2 * n).choose (n + 1) * (n + 1) ≤ (2 * n).choose n * (n + 1) := by
      rw [h2]
      exact Nat.mul_le_mul_left _ (Nat.le_succ n)
    exact Nat.le_of_mul_le_mul_right this (Nat.succ_pos n)
  zify [hle] at h1 h2 ⊢
  have hn : ((n : ℤ) + 1) ≠ 0 := by positivity
  apply mul_left_cancel₀ hn
  linear_combination h1 + h2
