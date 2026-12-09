-- Prove2me | solution 1 for RH1E6S13.group_003
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T19:12:56.530634+00:00
-- url     : https://prove2.me/submissions/48156fe9-38f0-464e-8c8d-b74ce372e551

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_75.hex_ac.Thm_RH1E6S13_part_003_0
import Theorems.hex_af.hex_69.Thm_RH1E6S13_part_003_1
import Theorems.hex_a6.hex_d2.Thm_RH1E6S13_part_003_2
import Theorems.hex_e4.hex_5c.Thm_RH1E6S13_part_003_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S13

theorem group_003 : RS5.BandZeros ((49259369522 : ℝ) / 65536) ((49295150009 : ℝ) / 65536) 1016 := by
  have g0 := part_003_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_003_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_003_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_003_3
  exact g3
end RH1E6S13
open RH1E6S13 in
theorem solution : RS5.BandZeros ((49259369522 : ℝ) / 65536) ((49295150009 : ℝ) / 65536) 1016 := by
  apply RH1E6S13.group_003 <;> assumption
