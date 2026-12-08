-- Prove2me | solution 1 for Airr_83ZS62.thm2_su14_su15_wv16_contraction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T09:38:12.132073+00:00
-- url     : https://prove2.me/submissions/f8e0f4bb-3ab1-4328-9291-c5f71b668026

import Theorems.hex_2e.hex_ad.Thm_Airr_83ZS62_lt_of_add_succ_z

open Airr_83ZS62

theorem solution :
    5499 < 10000 ∧ 8832 < 10000 ∧ 9585 < 10000 ∧ 9700 < 10000 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact lt_of_add_succ_z (k := 4500) rfl
  · exact lt_of_add_succ_z (k := 1167) rfl
  · exact lt_of_add_succ_z (k := 414) rfl
  · exact lt_of_add_succ_z (k := 299) rfl
