-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ar.Fan.int_eq_zero_of_forall_two_pow_dvd
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T11:24:28.191621+00:00
-- url     : https://prove2.me/submissions/496af63a-2e43-4750-849d-3955a2139329

import Mathlib
theorem solution (n : ℤ) (h : ∀ k : ℕ, (2 : ℤ) ^ k ∣ n) : n = 0 := by
  by_contra hn
  have := Int.le_of_dvd (by positivity) ((dvd_abs _ _).2 (h n.natAbs))
  have h2 : (n.natAbs : ℤ) < 2 ^ n.natAbs := by
    exact_mod_cast Nat.lt_two_pow_self
  have h3 : (|n| : ℤ) = n.natAbs := Int.abs_eq_natAbs n
  have h4 : 0 < n.natAbs := Int.natAbs_pos.2 hn
  omega
