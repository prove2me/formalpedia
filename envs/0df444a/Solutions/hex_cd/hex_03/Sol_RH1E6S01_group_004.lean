-- Prove2me | solution 1 for RH1E6S01.group_004
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-19T23:37:12.508085+00:00
-- url     : https://prove2.me/submissions/aedb6c23-8f1e-4caf-80d0-7fa4c4b917e3

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_61.hex_4a.Thm_RH1E6S01_part_004_0
import Theorems.hex_23.hex_04.Thm_RH1E6S01_part_004_1
import Theorems.hex_90.hex_01.Thm_RH1E6S01_part_004_2
import Theorems.hex_96.hex_a7.Thm_RH1E6S01_part_004_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S01

theorem group_004 : RS5.BandZeros ((9996243468 : ℝ) / 65536) ((10037678581 : ℝ) / 65536) 1016 := by
  have g0 := part_004_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_004_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_004_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_004_3
  exact g3
end RH1E6S01
open RH1E6S01 in
theorem solution : RS5.BandZeros ((9996243468 : ℝ) / 65536) ((10037678581 : ℝ) / 65536) 1016 := by
  apply RH1E6S01.group_004 <;> assumption
