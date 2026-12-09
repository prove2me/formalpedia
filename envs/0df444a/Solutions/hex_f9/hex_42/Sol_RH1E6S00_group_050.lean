-- Prove2me | solution 1 for RH1E6S00.group_050
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-19T22:33:40.89384+00:00
-- url     : https://prove2.me/submissions/0bb1361e-4258-4b17-abb2-a53a8e113070

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_f5.hex_da.Thm_RH1E6S00_part_050_0
import Theorems.hex_a5.hex_0b.Thm_RH1E6S00_part_050_1
import Theorems.hex_2c.hex_2a.Thm_RH1E6S00_part_050_2
import Theorems.hex_07.hex_33.Thm_RH1E6S00_part_050_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S00

theorem group_050 : RS5.BandZeros ((8683261932 : ℝ) / 65536) ((8725281474 : ℝ) / 65536) 1016 := by
  have g0 := part_050_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_050_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_050_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_050_3
  exact g3
end RH1E6S00
open RH1E6S00 in
theorem solution : RS5.BandZeros ((8683261932 : ℝ) / 65536) ((8725281474 : ℝ) / 65536) 1016 := by
  apply RH1E6S00.group_050 <;> assumption
