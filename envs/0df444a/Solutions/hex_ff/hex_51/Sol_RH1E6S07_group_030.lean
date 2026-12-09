-- Prove2me | solution 1 for RH1E6S07.group_030
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T00:30:36.412983+00:00
-- url     : https://prove2.me/submissions/0b65f368-4ae7-44bb-8170-9764bce9e2f8

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_65.hex_90.Thm_RH1E6S07_part_030_0
import Theorems.hex_83.hex_16.Thm_RH1E6S07_part_030_1
import Theorems.hex_cb.hex_ef.Thm_RH1E6S07_part_030_2
import Theorems.hex_13.hex_63.Thm_RH1E6S07_part_030_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S07

theorem group_030 : RS5.BandZeros ((30612015379 : ℝ) / 65536) ((30649329172 : ℝ) / 65536) 1016 := by
  have g0 := part_030_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_030_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_030_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_030_3
  exact g3
end RH1E6S07
open RH1E6S07 in
theorem solution : RS5.BandZeros ((30612015379 : ℝ) / 65536) ((30649329172 : ℝ) / 65536) 1016 := by
  apply RH1E6S07.group_030 <;> assumption
