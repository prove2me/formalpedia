-- Prove2me | solution 1 for LefebvreLemmas.comb_sum_neg_one_pow_choose_div_succ
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:31:49.914709+00:00
-- url     : https://prove2.me/submissions/39b4e92f-d986-4ffb-b57d-63c6cbc46147

import Mathlib

set_option autoImplicit false

theorem solution (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : ℚ) ^ k * n.choose k / (k + 1) = 1 / (n + 1) := by
  have h : ∀ k ∈ Finset.range (n + 1),
      (-1 : ℚ) ^ k * n.choose k / (k + 1) = -((-1 : ℚ) ^ (k + 1) * (n + 1).choose (k + 1)) / (n + 1) := by
    intro k _
    rw [div_eq_div_iff (by positivity) (by positivity)]
    have := Nat.add_one_mul_choose_eq n k
    have hq : ((n + 1 : ℕ) : ℚ) * (n.choose k : ℚ) = ((n + 1).choose (k + 1) : ℚ) * ((k + 1 : ℕ) : ℚ) := by
      exact_mod_cast this
    push_cast at hq
    rw [pow_succ]
    linear_combination (-1 : ℚ) ^ k * hq
  rw [Finset.sum_congr rfl h, ← Finset.sum_div]
  congr 1
  have h2 := Int.alternating_sum_range_choose (n := n + 1)
  rw [Finset.sum_range_succ'] at h2
  have h3 : (∑ k ∈ Finset.range (n + 1), (-1 : ℚ) ^ (k + 1) * ((n + 1).choose (k + 1) : ℚ)) + 1 = 0 := by
    have := congrArg (fun z : ℤ => (z : ℚ)) h2
    simpa using this
  rw [Finset.sum_neg_distrib]
  linarith
