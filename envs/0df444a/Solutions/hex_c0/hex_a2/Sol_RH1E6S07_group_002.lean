-- Prove2me | solution 1 for RH1E6S07.group_002
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T23:09:57.649458+00:00
-- url     : https://prove2.me/submissions/fcd27c55-4ec8-46c7-892a-1c06948fc232

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_dd.hex_f7.Thm_RH1E6S07_part_002_0
import Theorems.hex_eb.hex_8c.Thm_RH1E6S07_part_002_1
import Theorems.hex_b2.hex_14.Thm_RH1E6S07_part_002_2
import Theorems.hex_82.hex_9c.Thm_RH1E6S07_part_002_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S07

theorem group_002 : RS5.BandZeros ((29566036557 : ℝ) / 65536) ((29603449354 : ℝ) / 65536) 1016 := by
  have g0 := part_002_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_002_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_002_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_002_3
  exact g3
end RH1E6S07
open RH1E6S07 in
theorem solution : RS5.BandZeros ((29566036557 : ℝ) / 65536) ((29603449354 : ℝ) / 65536) 1016 := by
  apply RH1E6S07.group_002 <;> assumption
