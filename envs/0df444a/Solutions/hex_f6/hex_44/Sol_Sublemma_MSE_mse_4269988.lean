-- Prove2me | solution 1 for Sublemma.MSE.mse_4269988
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T20:53:27.24788+00:00
-- url     : https://prove2.me/submissions/87cdd63c-0422-448c-bcee-1aa7199bd51a

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Algebra.Order.Ring.Abs

set_option autoImplicit false

theorem solution : (∀ m t : ℤ, ∀ r : ℕ,
      min (2^r) t < m → m < max (2^r) t → 2 ≤ |2^r-t|) ∧
    (∃ p k m r t : ℕ,
      p.Prime ∧ p % 4 = 1 ∧ k % 4 = 1 ∧
      2 ≤ r ∧ t % 2 = 1 ∧ m % 2 = 1 ∧ p.Coprime m ∧
      m^2 = p^k + 2^r*t ∧ 2^r < m ∧ m < t ∧ p^k < m ∧ 2 < t - 2^r) := by
  constructor
  · intro m t r h1 h2
    rcases le_total ((2 : ℤ) ^ r) t with h | h
    · rw [min_eq_left h] at h1
      rw [max_eq_right h] at h2
      rw [abs_sub_comm]
      exact le_trans (by omega) (le_abs_self _)
    · rw [min_eq_right h] at h1
      rw [max_eq_left h] at h2
      exact le_trans (by omega) (le_abs_self _)
  · exact ⟨5, 1, 7, 2, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
