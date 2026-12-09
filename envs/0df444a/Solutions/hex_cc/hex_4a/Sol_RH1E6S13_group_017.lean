-- Prove2me | solution 1 for RH1E6S13.group_017
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T21:24:13.269826+00:00
-- url     : https://prove2.me/submissions/534805d8-9b8f-43d7-b106-a2b584cb6b24

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_26.hex_1a.Thm_RH1E6S13_part_017_0
import Theorems.hex_49.hex_a1.Thm_RH1E6S13_part_017_1
import Theorems.hex_5f.hex_bb.Thm_RH1E6S13_part_017_2
import Theorems.hex_74.hex_bb.Thm_RH1E6S13_part_017_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S13

theorem group_017 : RS5.BandZeros ((49760077381 : ℝ) / 65536) ((49795835756 : ℝ) / 65536) 1016 := by
  have g0 := part_017_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_017_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_017_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_017_3
  exact g3
end RH1E6S13
open RH1E6S13 in
theorem solution : RS5.BandZeros ((49760077381 : ℝ) / 65536) ((49795835756 : ℝ) / 65536) 1016 := by
  apply RH1E6S13.group_017 <;> assumption
