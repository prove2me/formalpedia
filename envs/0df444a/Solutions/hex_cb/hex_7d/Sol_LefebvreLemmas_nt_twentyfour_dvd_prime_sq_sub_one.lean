-- Prove2me | solution 1 for LefebvreLemmas.nt_twentyfour_dvd_prime_sq_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:49:38.242251+00:00
-- url     : https://prove2.me/submissions/d572fd40-0606-4016-80b1-79512882bb26

import Mathlib

set_option autoImplicit false
theorem solution (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) : 24 ∣ p ^ 2 - 1 := by
  have h2 : ¬ 2 ∣ p := fun h => (by omega : 2 ≠ p) ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 h)
  have h3 : ¬ 3 ∣ p := fun h => (by omega : 3 ≠ p) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 h)
  have hmod : p ^ 2 % 24 = 1 := by
    rw [Nat.pow_mod]
    generalize he : p % 24 = r
    have hr : r < 24 := by omega
    interval_cases r <;> first | rfl | omega
  have hpos : 0 < p ^ 2 := pow_pos hp.pos _
  omega
