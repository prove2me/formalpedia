-- Prove2me | solution 1 for RH1E6S14.group_029
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T04:23:24.024994+00:00
-- url     : https://prove2.me/submissions/88b479a7-27d9-4191-af04-d53b84508c7b

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_57.hex_31.Thm_RH1E6S14_part_029_0
import Theorems.hex_bb.hex_23.Thm_RH1E6S14_part_029_1
import Theorems.hex_15.hex_a1.Thm_RH1E6S14_part_029_2
import Theorems.hex_1d.hex_7d.Thm_RH1E6S14_part_029_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S14

theorem group_029 : RS5.BandZeros ((53460109187 : ℝ) / 65536) ((53495634766 : ℝ) / 65536) 1016 := by
  have g0 := part_029_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_029_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_029_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_029_3
  exact g3
end RH1E6S14
open RH1E6S14 in
theorem solution : RS5.BandZeros ((53460109187 : ℝ) / 65536) ((53495634766 : ℝ) / 65536) 1016 := by
  apply RH1E6S14.group_029 <;> assumption
