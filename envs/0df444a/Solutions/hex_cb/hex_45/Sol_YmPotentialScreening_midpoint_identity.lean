-- Prove2me | solution 1 for YmPotentialScreening.midpoint_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T04:31:43.134561+00:00
-- url     : https://prove2.me/submissions/00cbad76-0835-4566-8867-2fefdb86fd49

import Definitions.hex_44.hex_48.Def_PotentialScreeningCerts_9HD9T9
import Theorems.hex_d1.hex_6f.Thm_YmPotentialScreening_add_assoc_pure
import Theorems.hex_69.hex_46.Thm_YmPotentialScreening_add_comm_pure
import Theorems.hex_f5.hex_7e.Thm_YmPotentialScreening_mul_add_pure
import Theorems.hex_81.hex_28.Thm_YmPotentialScreening_succ_mul_pure
import Theorems.hex_02.hex_dd.Thm_YmPotentialScreening_zero_add_pure
import Theorems.hex_7f.hex_f6.Thm_YmPotentialScreening_zero_mul_pure

open YmPotentialScreening

theorem solution (k : Nat) : (k + 2) + k = 2 * (k + 1) := by
  rw [mul_add_pure 2 k 1, add_comm_pure (k + 2) k, ← add_assoc_pure k k 2]
  have h : k + k = 2 * k := by
    rw [succ_mul_pure 1 k, succ_mul_pure 0 k, zero_mul_pure, zero_add_pure]
  rw [h]
