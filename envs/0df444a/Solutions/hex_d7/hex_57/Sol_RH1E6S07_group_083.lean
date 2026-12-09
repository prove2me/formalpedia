-- Prove2me | solution 1 for RH1E6S07.group_083
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T03:51:02.650184+00:00
-- url     : https://prove2.me/submissions/99cc23a5-9bff-48e9-823b-e51b164818b3

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_d3.hex_57.Thm_RH1E6S07_part_083_0
import Theorems.hex_e2.hex_33.Thm_RH1E6S07_part_083_1
import Theorems.hex_92.hex_53.Thm_RH1E6S07_part_083_2
import Theorems.hex_21.hex_1d.Thm_RH1E6S07_part_083_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S07

theorem group_083 : RS5.BandZeros ((32583356740 : ℝ) / 65536) ((32620438511 : ℝ) / 65536) 1016 := by
  have g0 := part_083_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_083_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_083_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_083_3
  exact g3
end RH1E6S07
open RH1E6S07 in
theorem solution : RS5.BandZeros ((32583356740 : ℝ) / 65536) ((32620438511 : ℝ) / 65536) 1016 := by
  apply RH1E6S07.group_083 <;> assumption
