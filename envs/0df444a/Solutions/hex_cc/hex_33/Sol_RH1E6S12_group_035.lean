-- Prove2me | solution 1 for RH1E6S12.group_035
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T09:17:55.309791+00:00
-- url     : https://prove2.me/submissions/2836365a-90fc-4249-a3b9-787a888f0ff8

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_b5.hex_99.Thm_RH1E6S12_part_035_0
import Theorems.hex_6e.hex_94.Thm_RH1E6S12_part_035_1
import Theorems.hex_1a.hex_cb.Thm_RH1E6S12_part_035_2
import Theorems.hex_94.hex_38.Thm_RH1E6S12_part_035_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S12

theorem group_035 : RS5.BandZeros ((47133777111 : ℝ) / 65536) ((47169687655 : ℝ) / 65536) 1016 := by
  have g0 := part_035_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_035_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_035_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_035_3
  exact g3
end RH1E6S12
open RH1E6S12 in
theorem solution : RS5.BandZeros ((47133777111 : ℝ) / 65536) ((47169687655 : ℝ) / 65536) 1016 := by
  apply RH1E6S12.group_035 <;> assumption
