-- Prove2me | solution 1 for RH1E6S00.group_034
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-19T22:03:19.679711+00:00
-- url     : https://prove2.me/submissions/859e2191-df5a-461a-a08e-d06342bf77d9

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_a9.hex_4f.Thm_RH1E6S00_part_034_0
import Theorems.hex_0c.hex_e3.Thm_RH1E6S00_part_034_1
import Theorems.hex_05.hex_e4.Thm_RH1E6S00_part_034_2
import Theorems.hex_1b.hex_3e.Thm_RH1E6S00_part_034_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S00

theorem group_034 : RS5.BandZeros ((8008250536 : ℝ) / 65536) ((8050608150 : ℝ) / 65536) 1016 := by
  have g0 := part_034_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_034_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_034_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_034_3
  exact g3
end RH1E6S00
open RH1E6S00 in
theorem solution : RS5.BandZeros ((8008250536 : ℝ) / 65536) ((8050608150 : ℝ) / 65536) 1016 := by
  apply RH1E6S00.group_034 <;> assumption
