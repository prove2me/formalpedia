-- Prove2me | solution 1 for AllKCycleCompleteSNFCore.coprime_of_dvd_right
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T09:53:38.208487+00:00
-- url     : https://prove2.me/submissions/5a9124e9-839f-4269-a03f-5fc471668674

import Definitions.hex_d2.hex_b4.Def_AllKCycleCompleteSNFCore_8QASAT

open AllKCycleCompleteSNFCore

theorem solution {a b c : Nat} (h : Nat.gcd a c = 1) (hb : b ∣ c) :
    Nat.gcd a b = 1 := by
  apply Nat.eq_one_of_dvd_one
  have h1 : Nat.gcd a b ∣ a := Nat.gcd_dvd_left a b
  have h2 : Nat.gcd a b ∣ c := Nat.dvd_trans (Nat.gcd_dvd_right a b) hb
  have h3 : Nat.gcd a b ∣ Nat.gcd a c := Nat.dvd_gcd h1 h2
  rw [h] at h3
  exact h3
