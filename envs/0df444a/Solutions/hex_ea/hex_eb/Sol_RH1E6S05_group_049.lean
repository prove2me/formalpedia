-- Prove2me | solution 1 for RH1E6S05.group_049
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T14:31:53.722855+00:00
-- url     : https://prove2.me/submissions/e874f4df-5947-4458-8c12-3b910a98df88

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_1a.hex_d6.Thm_RH1E6S05_part_049_0
import Theorems.hex_6a.hex_1b.Thm_RH1E6S05_part_049_1
import Theorems.hex_6d.hex_7a.Thm_RH1E6S05_part_049_2
import Theorems.hex_88.hex_01.Thm_RH1E6S05_part_049_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S05

theorem group_049 : RS5.BandZeros ((24806752611 : ℝ) / 65536) ((24844743033 : ℝ) / 65536) 1016 := by
  have g0 := part_049_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_049_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_049_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_049_3
  exact g3
end RH1E6S05
open RH1E6S05 in
theorem solution : RS5.BandZeros ((24806752611 : ℝ) / 65536) ((24844743033 : ℝ) / 65536) 1016 := by
  apply RH1E6S05.group_049 <;> assumption
