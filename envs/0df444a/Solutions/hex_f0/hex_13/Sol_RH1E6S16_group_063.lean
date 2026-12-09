-- Prove2me | solution 1 for RH1E6S16.group_063
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T18:09:08.133307+00:00
-- url     : https://prove2.me/submissions/4f3d7cd7-f43a-48ef-8e2f-d2c08f46bb03

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_a1.hex_77.Thm_RH1E6S16_part_063_0
import Theorems.hex_f0.hex_54.Thm_RH1E6S16_part_063_1
import Theorems.hex_9a.hex_c9.Thm_RH1E6S16_part_063_2
import Theorems.hex_3f.hex_f3.Thm_RH1E6S16_part_063_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S16

theorem group_063 : RS5.BandZeros ((61198963286 : ℝ) / 65536) ((61234090675 : ℝ) / 65536) 1016 := by
  have g0 := part_063_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_063_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_063_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_063_3
  exact g3
end RH1E6S16
open RH1E6S16 in
theorem solution : RS5.BandZeros ((61198963286 : ℝ) / 65536) ((61234090675 : ℝ) / 65536) 1016 := by
  apply RH1E6S16.group_063 <;> assumption
