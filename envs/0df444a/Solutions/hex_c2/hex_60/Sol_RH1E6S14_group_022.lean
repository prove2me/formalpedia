-- Prove2me | solution 1 for RH1E6S14.group_022
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T03:58:41.906273+00:00
-- url     : https://prove2.me/submissions/2104a8d6-dd76-4e46-852b-d18fd824c9c2

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_6e.hex_85.Thm_RH1E6S14_part_022_0
import Theorems.hex_53.hex_df.Thm_RH1E6S14_part_022_1
import Theorems.hex_4d.hex_a2.Thm_RH1E6S14_part_022_2
import Theorems.hex_7b.hex_f1.Thm_RH1E6S14_part_022_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S14

theorem group_022 : RS5.BandZeros ((53211322631 : ℝ) / 65536) ((53246885320 : ℝ) / 65536) 1016 := by
  have g0 := part_022_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_022_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_022_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_022_3
  exact g3
end RH1E6S14
open RH1E6S14 in
theorem solution : RS5.BandZeros ((53211322631 : ℝ) / 65536) ((53246885320 : ℝ) / 65536) 1016 := by
  apply RH1E6S14.group_022 <;> assumption
