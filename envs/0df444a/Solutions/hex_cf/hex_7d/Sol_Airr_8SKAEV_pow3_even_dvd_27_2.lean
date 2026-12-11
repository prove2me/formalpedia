-- Prove2me | solution 2 for Airr_8SKAEV.pow3_even_dvd_27
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:50:44.152285+00:00
-- url     : https://prove2.me/submissions/ea0838df-0053-4671-a499-4328e0119320

import Definitions.hex_19.hex_22.Def_PaleyPeisertDistanceSNFCore_8SKAEV
import Theorems.hex_4c.hex_02.Thm_Airr_8SKAEV_pow3_even_dvd_81

open Airr_8SKAEV

theorem solution (s : Nat) (hs : s ≥ 2) : 27 ∣ 3 ^ (2 * s) := by
  exact Nat.dvd_trans (by decide : 27 ∣ 81) (pow3_even_dvd_81 s hs)
