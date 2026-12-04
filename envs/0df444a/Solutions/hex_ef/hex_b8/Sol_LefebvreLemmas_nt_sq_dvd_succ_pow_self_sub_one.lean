-- Prove2me | solution 1 for LefebvreLemmas.nt_sq_dvd_succ_pow_self_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:48:18.008718+00:00
-- url     : https://prove2.me/submissions/d1446632-ee7e-476f-b3b0-dc21030c6c2d

import Mathlib

set_option autoImplicit false
theorem solution (n : ℕ) : n ^ 2 ∣ (n + 1) ^ n - 1 := by
  have hd : (n : ℤ) ∣ ((n : ℤ) + 1) - 1 := by simp
  have hh := dvd_sub_pow_of_dvd_sub hd 1
  have hpos : 1 ≤ (n + 1) ^ n := Nat.one_le_pow _ _ (by omega)
  zify [hpos]
  simpa using hh
