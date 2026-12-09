-- Prove2me | solution 1 for RH1E6S16.group_092
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T19:40:37.000269+00:00
-- url     : https://prove2.me/submissions/51aa70f6-27fb-4731-86bc-d7027c2dcbca

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_aa.hex_a0.Thm_RH1E6S16_part_092_0
import Theorems.hex_b9.hex_77.Thm_RH1E6S16_part_092_1
import Theorems.hex_c4.hex_df.Thm_RH1E6S16_part_092_2
import Theorems.hex_a5.hex_d5.Thm_RH1E6S16_part_092_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S16

theorem group_092 : RS5.BandZeros ((62217004170 : ℝ) / 65536) ((62252083202 : ℝ) / 65536) 1016 := by
  have g0 := part_092_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_092_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_092_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_092_3
  exact g3
end RH1E6S16
open RH1E6S16 in
theorem solution : RS5.BandZeros ((62217004170 : ℝ) / 65536) ((62252083202 : ℝ) / 65536) 1016 := by
  apply RH1E6S16.group_092 <;> assumption
