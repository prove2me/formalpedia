-- Prove2me | solution 1 for IlanSharonWolfson2026.cor521
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T04:16:58.121173+00:00
-- url     : https://prove2.me/submissions/10214532-7889-4869-8240-9ec4b62531dc

import Definitions.hex_b8.hex_df.Def_IlanSharonWolfson2026_Defs
import Mathlib

namespace IlanSharonWolfson2026.Dev

open IlanSharonWolfson2026


theorem cor521' (K : ℕ) : d0 K 2 = if K % 2 = 1 then K else K / 2 := by
  unfold d0
  rcases Nat.mod_two_eq_zero_or_one K with h | h
  · have h2 : Nat.gcd K 2 = 2 := by
      have : 2 ∣ K := Nat.dvd_of_mod_eq_zero h
      exact Nat.gcd_eq_right this
    rw [h2, if_neg (by omega)]
  · have h2 : Nat.gcd K 2 = 1 := by
      have : Nat.Coprime K 2 := by
        rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
        omega
      exact this
    rw [h2, if_pos h, Nat.div_one]


end IlanSharonWolfson2026.Dev

open IlanSharonWolfson2026


theorem solution (K : ℕ) : d0 K 2 = if K % 2 = 1 then K else K / 2 :=
  Dev.cor521' K
