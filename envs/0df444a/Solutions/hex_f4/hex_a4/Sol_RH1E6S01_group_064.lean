-- Prove2me | solution 1 for RH1E6S01.group_064
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T01:41:46.148524+00:00
-- url     : https://prove2.me/submissions/abdb2130-b53c-4c41-967f-e59048aebf37

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_a5.hex_d3.Thm_RH1E6S01_part_064_0
import Theorems.hex_d7.hex_9d.Thm_RH1E6S01_part_064_1
import Theorems.hex_72.hex_87.Thm_RH1E6S01_part_064_2
import Theorems.hex_45.hex_6d.Thm_RH1E6S01_part_064_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S01

theorem group_064 : RS5.BandZeros ((12454513119 : ℝ) / 65536) ((12495067106 : ℝ) / 65536) 1016 := by
  have g0 := part_064_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_064_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_064_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_064_3
  exact g3
end RH1E6S01
open RH1E6S01 in
theorem solution : RS5.BandZeros ((12454513119 : ℝ) / 65536) ((12495067106 : ℝ) / 65536) 1016 := by
  apply RH1E6S01.group_064 <;> assumption
