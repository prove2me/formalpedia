-- Prove2me | solution 1 for Airr_83ZS62.thm5_su14_su15_casimirs_and_ratio
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T09:39:00.567345+00:00
-- url     : https://prove2.me/submissions/fea9c374-ae16-4090-a314-a23576472481

import Theorems.hex_2e.hex_ad.Thm_Airr_83ZS62_lt_of_add_succ_z

open Airr_83ZS62

theorem solution :
    (14 * 14 - 1 < 2 * 15 * 12) ∧ (15 * 15 - 1 < 2 * 16 * 13) ∧
    (992 * 10133 < 10052 * 1000) := by
  refine ⟨?_, ?_, ?_⟩
  · exact lt_of_add_succ_z (k := 164) rfl
  · exact lt_of_add_succ_z (k := 191) rfl
  · exact lt_of_add_succ_z (k := 63) rfl
