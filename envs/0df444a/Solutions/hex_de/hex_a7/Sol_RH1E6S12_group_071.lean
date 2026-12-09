-- Prove2me | solution 1 for RH1E6S12.group_071
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T16:55:55.280271+00:00
-- url     : https://prove2.me/submissions/bf56d3d4-88ab-4593-b290-7f9d4ae1348d

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_90.hex_f4.Thm_RH1E6S12_part_071_0
import Theorems.hex_e1.hex_03.Thm_RH1E6S12_part_071_1
import Theorems.hex_52.hex_9f.Thm_RH1E6S12_part_071_2
import Theorems.hex_9f.hex_1b.Thm_RH1E6S12_part_071_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S12

theorem group_071 : RS5.BandZeros ((48425286180 : ℝ) / 65536) ((48461121821 : ℝ) / 65536) 1016 := by
  have g0 := part_071_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_071_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_071_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_071_3
  exact g3
end RH1E6S12
open RH1E6S12 in
theorem solution : RS5.BandZeros ((48425286180 : ℝ) / 65536) ((48461121821 : ℝ) / 65536) 1016 := by
  apply RH1E6S12.group_071 <;> assumption
