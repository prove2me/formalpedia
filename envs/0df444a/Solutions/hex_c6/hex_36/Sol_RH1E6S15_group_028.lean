-- Prove2me | solution 1 for RH1E6S15.group_028
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T09:47:40.479122+00:00
-- url     : https://prove2.me/submissions/04656d52-7071-40b7-bae0-682b84879d2d

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_20.hex_10.Thm_RH1E6S15_part_028_0
import Theorems.hex_9d.hex_7f.Thm_RH1E6S15_part_028_1
import Theorems.hex_06.hex_41.Thm_RH1E6S15_part_028_2
import Theorems.hex_6a.hex_a0.Thm_RH1E6S15_part_028_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S15

theorem group_028 : RS5.BandZeros ((56696276745 : ℝ) / 65536) ((56731629970 : ℝ) / 65536) 1016 := by
  have g0 := part_028_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_028_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_028_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_028_3
  exact g3
end RH1E6S15
open RH1E6S15 in
theorem solution : RS5.BandZeros ((56696276745 : ℝ) / 65536) ((56731629970 : ℝ) / 65536) 1016 := by
  apply RH1E6S15.group_028 <;> assumption
