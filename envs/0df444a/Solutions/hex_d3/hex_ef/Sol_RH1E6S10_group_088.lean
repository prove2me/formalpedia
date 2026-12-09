-- Prove2me | solution 1 for RH1E6S10.group_088
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T03:06:35.719786+00:00
-- url     : https://prove2.me/submissions/fc6ee141-81c8-474f-8c1d-3334c945ea35

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_b2.hex_5b.Thm_RH1E6S10_part_088_0
import Theorems.hex_26.hex_09.Thm_RH1E6S10_part_088_1
import Theorems.hex_3a.hex_3d.Thm_RH1E6S10_part_088_2
import Theorems.hex_fe.hex_65.Thm_RH1E6S10_part_088_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S10

theorem group_088 : RS5.BandZeros ((42521219947 : ℝ) / 65536) ((42557456106 : ℝ) / 65536) 1016 := by
  have g0 := part_088_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_088_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_088_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_088_3
  exact g3
end RH1E6S10
open RH1E6S10 in
theorem solution : RS5.BandZeros ((42521219947 : ℝ) / 65536) ((42557456106 : ℝ) / 65536) 1016 := by
  apply RH1E6S10.group_088 <;> assumption
