-- Prove2me | solution 1 for LefebvreLemmas.comb_two_mul_sum_choose_lt_add_central
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:31:49.882328+00:00
-- url     : https://prove2.me/submissions/1ce47f21-11d2-472a-90db-c9f8e7dc1a07

import Mathlib

set_option autoImplicit false

theorem solution (n : ℕ) :
    2 * ∑ k ∈ Finset.range n, (2 * n).choose k + (2 * n).choose n = 4 ^ n := by
  have htot : ∑ k ∈ Finset.range (2 * n + 1), (2 * n).choose k = 4 ^ n := by
    rw [Nat.sum_range_choose, pow_mul]
    norm_num
  rw [show 2 * n + 1 = n + (n + 1) by ring, Finset.sum_range_add, Finset.sum_range_succ'] at htot
  -- the upper half of the row mirrors the lower half
  have hrefl : ∑ j ∈ Finset.range n, (2 * n).choose (n + (j + 1))
      = ∑ k ∈ Finset.range n, (2 * n).choose k := by
    rw [← Finset.sum_range_reflect (fun k => (2 * n).choose k) n]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj := Finset.mem_range.mp hj
    exact Nat.choose_symm_of_eq_add (by omega)
  rw [hrefl, add_zero] at htot
  omega
