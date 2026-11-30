-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.avoid_prob
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:18:14.379159+00:00
-- url     : https://prove2.me/submissions/17bbc1c9-8508-4f80-a3e7-3bff33ba0bf8

import Mathlib
set_option autoImplicit false
theorem solution (n a : ℕ) (ha : a ≤ n) (m : ℕ) :
    Nat.choose a m * n ^ m ≤ a ^ m * Nat.choose n m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have key : (a - m) * n ≤ a * (n - m) := by
      rcases le_or_gt m a with h | h
      · rw [Nat.sub_mul, Nat.mul_sub]
        have : a * m ≤ m * n := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left m ha
        omega
      · rw [Nat.sub_eq_zero_of_le h.le, Nat.zero_mul]; exact Nat.zero_le _
    have hA := Nat.choose_succ_right_eq a m
    have hN := Nat.choose_succ_right_eq n m
    have h2 : Nat.choose a (m + 1) * n ^ (m + 1) * (m + 1) ≤
        a ^ (m + 1) * Nat.choose n (m + 1) * (m + 1) := by
      calc Nat.choose a (m + 1) * n ^ (m + 1) * (m + 1)
          = (Nat.choose a m * n ^ m) * ((a - m) * n) := by
            calc Nat.choose a (m + 1) * n ^ (m + 1) * (m + 1)
                = (Nat.choose a (m + 1) * (m + 1)) * n ^ m * n := by rw [pow_succ]; ring
              _ = (Nat.choose a m * (a - m)) * n ^ m * n := by rw [hA]
              _ = (Nat.choose a m * n ^ m) * ((a - m) * n) := by ring
        _ ≤ (a ^ m * Nat.choose n m) * (a * (n - m)) := Nat.mul_le_mul ih key
        _ = a ^ (m + 1) * Nat.choose n (m + 1) * (m + 1) := by
            calc (a ^ m * Nat.choose n m) * (a * (n - m))
                = a ^ m * a * (Nat.choose n m * (n - m)) := by ring
              _ = a ^ m * a * (Nat.choose n (m + 1) * (m + 1)) := by rw [hN]
              _ = a ^ (m + 1) * Nat.choose n (m + 1) * (m + 1) := by rw [pow_succ]; ring
    exact Nat.le_of_mul_le_mul_right h2 (Nat.succ_pos m)
