-- Prove2me | solution 1 for LefebvreLemmas.nt_three_pow_succ_dvd_two_pow_three_pow_add_one
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:48:37.277647+00:00
-- url     : https://prove2.me/submissions/0ed458fc-8eea-43b5-a2ee-c28a8d20b695

import Mathlib

set_option autoImplicit false
theorem solution (n : ℕ) : 3 ^ (n + 1) ∣ 2 ^ (3 ^ n) + 1 := by
  have h := dvd_sub_pow_of_dvd_sub (p := 3) (a := (2 : ℤ)) (b := -1) (by norm_num) n
  have ho : Odd (3 ^ n : ℕ) := (show Odd (3 : ℕ) by decide).pow
  have hh : (3 : ℤ) ^ (n + 1) ∣ 2 ^ (3 ^ n) + 1 := by simpa [ho.neg_one_pow] using h
  exact_mod_cast hh
