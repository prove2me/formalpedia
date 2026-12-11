-- Prove2me | solution 2 for YM183.stationary_heatbath_sweep_invariant
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:44:27.115463+00:00
-- url     : https://prove2.me/submissions/c9d07c58-84b8-4ed7-a858-d0e600c6ac05

import Theorems.hex_f2.hex_1a.Thm_YM183_nat_add_le_add_left_c
import Theorems.hex_b6.hex_78.Thm_YM183_nat_le_of_mul_le_mul_left_c
import Theorems.hex_07.hex_43.Thm_YM183_nat_mul_le_mul_left_c

open YM183

theorem solution
    (D a_int a_ext B d_prev d_next : Nat)
    (hD : 0 < D)
    (h_step : D * d_next ≤ a_ext * D + a_int * d_prev)
    (h_prev : d_prev ≤ B)
    (h_fp : a_ext * D + a_int * B ≤ D * B) :
    d_next ≤ B := by
  have hmul : a_int * d_prev ≤ a_int * B := nat_mul_le_mul_left_c a_int d_prev B h_prev
  have hcomb : D * d_next ≤ D * B :=
    Nat.le_trans h_step (Nat.le_trans (nat_add_le_add_left_c (a_ext * D) (a_int * d_prev) (a_int * B) hmul) h_fp)
  exact nat_le_of_mul_le_mul_left_c D d_next B hD hcomb
