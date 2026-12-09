-- Prove2me | solution 1 for RH1E6S13.group_050
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T23:49:17.143923+00:00
-- url     : https://prove2.me/submissions/a6c736b6-06a4-4836-8f70-0c690ec85f54

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_42.hex_11.Thm_RH1E6S13_part_050_0
import Theorems.hex_21.hex_64.Thm_RH1E6S13_part_050_1
import Theorems.hex_04.hex_3a.Thm_RH1E6S13_part_050_2
import Theorems.hex_85.hex_2a.Thm_RH1E6S13_part_050_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S13

theorem group_050 : RS5.BandZeros ((50938666240 : ℝ) / 65536) ((50974344477 : ℝ) / 65536) 1016 := by
  have g0 := part_050_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_050_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_050_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_050_3
  exact g3
end RH1E6S13
open RH1E6S13 in
theorem solution : RS5.BandZeros ((50938666240 : ℝ) / 65536) ((50974344477 : ℝ) / 65536) 1016 := by
  apply RH1E6S13.group_050 <;> assumption
