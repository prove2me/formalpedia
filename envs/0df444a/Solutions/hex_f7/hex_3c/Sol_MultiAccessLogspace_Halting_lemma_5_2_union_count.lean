-- Prove2me | solution 1 for MultiAccessLogspace.Halting.lemma_5_2_union_count
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:51:03.138799+00:00
-- url     : https://prove2.me/submissions/9b6f15a7-5950-40c3-8b91-c41ae97c62cf

import Mathlib

theorem solution (T m : ℕ) : (∑ j ∈ Finset.range m, T ^ j) * T ≤ (T + 1) ^ m := by
  have key : ∀ m, ∑ j ∈ Finset.range (m + 1), T ^ j ≤ (T + 1) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have e : ∑ j ∈ Finset.range (m + 1 + 1), T ^ j = 1 + T * ∑ j ∈ Finset.range (m + 1), T ^ j := by
        rw [Finset.sum_range_succ', Finset.mul_sum]
        simp [pow_succ, mul_comm, add_comm]
      rw [e, pow_succ]
      nlinarith [Nat.one_le_pow m (T + 1) (by omega)]
  have e2 : ∑ j ∈ Finset.range (m + 1), T ^ j = 1 + (∑ j ∈ Finset.range m, T ^ j) * T := by
    rw [Finset.sum_range_succ', Finset.sum_mul]
    simp [pow_succ, add_comm]
  have := key m
  omega
