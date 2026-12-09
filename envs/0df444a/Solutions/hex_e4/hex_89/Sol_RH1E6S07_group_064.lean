-- Prove2me | solution 1 for RH1E6S07.group_064
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T02:07:00.165179+00:00
-- url     : https://prove2.me/submissions/0a3190f7-126d-4fb9-8e81-ac0d4cfb9346

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_a0.hex_77.Thm_RH1E6S07_part_064_0
import Theorems.hex_3b.hex_58.Thm_RH1E6S07_part_064_1
import Theorems.hex_6d.hex_42.Thm_RH1E6S07_part_064_2
import Theorems.hex_04.hex_b3.Thm_RH1E6S07_part_064_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S07

theorem group_064 : RS5.BandZeros ((31877893844 : ℝ) / 65536) ((31915075102 : ℝ) / 65536) 1016 := by
  have g0 := part_064_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_064_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_064_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_064_3
  exact g3
end RH1E6S07
open RH1E6S07 in
theorem solution : RS5.BandZeros ((31877893844 : ℝ) / 65536) ((31915075102 : ℝ) / 65536) 1016 := by
  apply RH1E6S07.group_064 <;> assumption
