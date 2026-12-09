-- Prove2me | solution 1 for RH1E6S17.group_018
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T20:46:33.201766+00:00
-- url     : https://prove2.me/submissions/87ed76e6-cb0f-4088-b9c8-807688750628

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_a8.hex_88.Thm_RH1E6S17_part_018_0
import Theorems.hex_37.hex_b5.Thm_RH1E6S17_part_018_1
import Theorems.hex_da.hex_93.Thm_RH1E6S17_part_018_2
import Theorems.hex_4d.hex_be.Thm_RH1E6S17_part_018_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S17

theorem group_018 : RS5.BandZeros ((62890357687 : ℝ) / 65536) ((62925406154 : ℝ) / 65536) 1016 := by
  have g0 := part_018_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_018_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_018_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_018_3
  exact g3
end RH1E6S17
open RH1E6S17 in
theorem solution : RS5.BandZeros ((62890357687 : ℝ) / 65536) ((62925406154 : ℝ) / 65536) 1016 := by
  apply RH1E6S17.group_018 <;> assumption
