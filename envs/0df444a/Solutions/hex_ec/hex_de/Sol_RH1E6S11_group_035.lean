-- Prove2me | solution 1 for RH1E6S11.group_035
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T04:50:41.98305+00:00
-- url     : https://prove2.me/submissions/185e267c-7dd9-41cf-8f52-e13dca6e5294

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_d1.hex_af.Thm_RH1E6S11_part_035_0
import Theorems.hex_3c.hex_93.Thm_RH1E6S11_part_035_1
import Theorems.hex_4c.hex_6c.Thm_RH1E6S11_part_035_2
import Theorems.hex_af.hex_69.Thm_RH1E6S11_part_035_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S11

theorem group_035 : RS5.BandZeros ((43864895469 : ℝ) / 65536) ((43901034289 : ℝ) / 65536) 1016 := by
  have g0 := part_035_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_035_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_035_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_035_3
  exact g3
end RH1E6S11
open RH1E6S11 in
theorem solution : RS5.BandZeros ((43864895469 : ℝ) / 65536) ((43901034289 : ℝ) / 65536) 1016 := by
  apply RH1E6S11.group_035 <;> assumption
