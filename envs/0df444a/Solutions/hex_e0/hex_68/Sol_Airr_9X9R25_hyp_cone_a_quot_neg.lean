-- Prove2me | solution 1 for Airr_9X9R25.hyp_cone_a_quot_neg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:31:16.776897+00:00
-- url     : https://prove2.me/submissions/fd1eecbd-7912-4ca5-857c-8583b900bf91

import Theorems.hex_54.hex_d6.Thm_Airr_9X9R25_nat_mul_pred_add

open Airr_9X9R25

theorem solution (a eps k N : Nat) (ha : 1 ≤ a) (heps : eps ≤ 1) (hk : k < N) :
    eps * (a - 1) * k < a * N := by
  have hN : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le k) hk
  rcases Nat.eq_zero_or_pos eps with rfl | _
  · have haN : 0 < a * N := Nat.mul_pos ha hN
    omega
  · have he1 : eps = 1 := by omega
    subst he1
    have hle : (a - 1) * k ≤ (a - 1) * N := Nat.mul_le_mul_left (a - 1) (Nat.le_of_lt hk)
    have hsplit : (a - 1) * N + N = a * N := nat_mul_pred_add a N ha
    rw [Nat.one_mul]
    omega
