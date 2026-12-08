-- Prove2me | solution 1 for KCycleSpectrumSNFCore.coprime_k_succ_mul
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T16:48:54.754513+00:00
-- url     : https://prove2.me/submissions/b9452876-cf4e-4c9b-848c-bfa7cc41ddbc

import Definitions.hex_d5.hex_33.Def_KCycleSpectrumSNFCore_82Y85R

open KCycleSpectrumSNFCore

theorem solution (k q : Nat) : Nat.gcd k (q * k + 1) = 1 := by
  apply Nat.eq_one_of_dvd_one
  have hd1 : Nat.gcd k (q * k + 1) ∣ k := Nat.gcd_dvd_left k (q * k + 1)
  have hd2 : Nat.gcd k (q * k + 1) ∣ q * k + 1 := Nat.gcd_dvd_right k (q * k + 1)
  have hd3 : Nat.gcd k (q * k + 1) ∣ q * k := Nat.dvd_trans hd1 (Nat.dvd_mul_left k q)
  have hsub : Nat.gcd k (q * k + 1) ∣ (q * k + 1) - q * k := Nat.dvd_sub hd2 hd3
  have heq : (q * k + 1) - q * k = 1 := Nat.add_sub_cancel_left (q * k) 1
  rw [heq] at hsub
  exact hsub
