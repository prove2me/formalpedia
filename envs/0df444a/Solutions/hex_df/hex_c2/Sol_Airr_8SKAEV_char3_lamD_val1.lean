-- Prove2me | solution 1 for Airr_8SKAEV.char3_lamD_val1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:51:18.194294+00:00
-- url     : https://prove2.me/submissions/2c6c3e58-61a3-43e7-a830-e487672a2d13

import Definitions.hex_19.hex_22.Def_PaleyPeisertDistanceSNFCore_8SKAEV
import Theorems.hex_8d.hex_fe.Thm_Airr_8SKAEV_pow3_even_dvd_9
import Theorems.hex_e5.hex_99.Thm_Airr_8SKAEV_pow3_even_mod4

open Airr_8SKAEV

theorem solution (s : Nat) (hs : s ≥ 1) :
    let q := 3 ^ (2 * s)
    2 ∣ (3 * (q - 1)) ∧ 3 ∣ (3 * (q - 1) / 2) ∧ ¬ (9 ∣ (3 * (q - 1) / 2)) := by
  intro q
  have h2s : 2 * s ≥ 2 := by omega
  have h9 : 9 ∣ q := pow3_even_dvd_9 s hs
  have hq9 : q ≥ 9 := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 3) h2s
    omega
  have hm4 : q % 4 = 1 := pow3_even_mod4 s
  have h2 : 2 ∣ (3 * (q - 1)) := by omega
  rcases h9 with ⟨k, hk⟩
  have hk_ge : k ≥ 1 := by omega
  have hdiv : 3 * (q - 1) / 2 = 3 * ((9 * k - 1) / 2) := by omega
  have hn9 : ¬ (9 ∣ (3 * (q - 1) / 2)) := by
    rw [hdiv]
    intro h
    rcases h with ⟨m, hm⟩
    omega
  exact ⟨h2, ⟨(9 * k - 1) / 2, hdiv⟩, hn9⟩
