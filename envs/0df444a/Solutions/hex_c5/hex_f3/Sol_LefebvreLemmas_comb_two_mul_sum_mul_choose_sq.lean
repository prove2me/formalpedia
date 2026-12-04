-- Prove2me | solution 1 for LefebvreLemmas.comb_two_mul_sum_mul_choose_sq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:21:53.55748+00:00
-- url     : https://prove2.me/submissions/ed542946-7bbd-44b1-a5ea-cef42f9f2cb8

import Mathlib

set_option autoImplicit false
theorem solution (n : ℕ) :
    2 * ∑ k ∈ Finset.range (n + 1), k * n.choose k ^ 2 = n * (2 * n).choose n := by
  have h := Finset.sum_flip (n := n) (fun k => k * n.choose k ^ 2)
  calc
    _ = (∑ k ∈ Finset.range (n+1), (n-k) * n.choose (n-k) ^ 2) + ∑ k ∈ Finset.range (n+1), k * n.choose k ^ 2 := by rw [h, two_mul]
    _ = ∑ k ∈ Finset.range (n+1), n * n.choose k ^ 2 := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      have hk' := Finset.mem_range_succ_iff.mp hk
      rw [Nat.choose_symm hk', ← add_mul, Nat.sub_add_cancel hk']
    _ = _ := by rw [← Finset.mul_sum, Nat.sum_range_choose_sq]
