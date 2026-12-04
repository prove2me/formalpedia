-- Prove2me | solution 1 for LefebvreLemmas.comb_catalan_eq_choose_sub_choose
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:26:59.362549+00:00
-- url     : https://prove2.me/submissions/eff82461-b0fc-4d8c-846f-7bb4597c164d

import Mathlib

set_option autoImplicit false
theorem solution (n : ℕ) :
    catalan n = (2 * n).choose n - (2 * n).choose (n + 1) := by
  have h := succ_mul_catalan_eq_centralBinom n
  rw [Nat.centralBinom_eq_two_mul_choose] at h
  have g := Nat.choose_succ_right_eq (2 * n) n
  rw [show 2 * n - n = n by omega] at g
  have eq : catalan n + (2 * n).choose (n+1) = (2*n).choose n := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n)
    nlinarith
  omega
