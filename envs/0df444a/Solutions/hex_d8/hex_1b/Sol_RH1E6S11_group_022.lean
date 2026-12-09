-- Prove2me | solution 1 for RH1E6S11.group_022
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T04:16:52.627305+00:00
-- url     : https://prove2.me/submissions/46ed6be0-3349-4caa-ae05-d91aa9071dac

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_a7.hex_fe.Thm_RH1E6S11_part_022_0
import Theorems.hex_fe.hex_62.Thm_RH1E6S11_part_022_1
import Theorems.hex_1c.hex_87.Thm_RH1E6S11_part_022_2
import Theorems.hex_2b.hex_ee.Thm_RH1E6S11_part_022_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S11

theorem group_022 : RS5.BandZeros ((43394864655 : ℝ) / 65536) ((43431028223 : ℝ) / 65536) 1016 := by
  have g0 := part_022_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_022_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_022_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_022_3
  exact g3
end RH1E6S11
open RH1E6S11 in
theorem solution : RS5.BandZeros ((43394864655 : ℝ) / 65536) ((43431028223 : ℝ) / 65536) 1016 := by
  apply RH1E6S11.group_022 <;> assumption
