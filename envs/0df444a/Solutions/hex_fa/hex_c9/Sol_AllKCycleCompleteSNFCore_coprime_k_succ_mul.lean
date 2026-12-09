-- Prove2me | solution 1 for AllKCycleCompleteSNFCore.coprime_k_succ_mul
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T09:53:26.909969+00:00
-- url     : https://prove2.me/submissions/f1c070ac-c7a7-49a1-9cc1-0a0303da903f

import Definitions.hex_d2.hex_b4.Def_AllKCycleCompleteSNFCore_8QASAT

open AllKCycleCompleteSNFCore

theorem solution (k m : Nat) : Nat.gcd k (m * k + 1) = 1 := by
  apply Nat.eq_one_of_dvd_one
  have hd1 : Nat.gcd k (m * k + 1) ∣ k := Nat.gcd_dvd_left k (m * k + 1)
  have hd2 : Nat.gcd k (m * k + 1) ∣ m * k + 1 := Nat.gcd_dvd_right k (m * k + 1)
  have hd3 : Nat.gcd k (m * k + 1) ∣ m * k := Nat.dvd_trans hd1 (Nat.dvd_mul_left k m)
  have hsub : Nat.gcd k (m * k + 1) ∣ (m * k + 1) - m * k := Nat.dvd_sub hd2 hd3
  rw [Nat.add_sub_cancel_left (m * k) 1] at hsub
  exact hsub
