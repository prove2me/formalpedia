-- Prove2me | solution 1 for RH1E6S10.group_081
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T02:46:45.905157+00:00
-- url     : https://prove2.me/submissions/6dae0b0d-4274-41a2-ab58-223d2f822808

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_65.hex_77.Thm_RH1E6S10_part_081_0
import Theorems.hex_f9.hex_6d.Thm_RH1E6S10_part_081_1
import Theorems.hex_ee.hex_1c.Thm_RH1E6S10_part_081_2
import Theorems.hex_e4.hex_66.Thm_RH1E6S10_part_081_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S10

theorem group_081 : RS5.BandZeros ((42267500700 : ℝ) / 65536) ((42303755643 : ℝ) / 65536) 1016 := by
  have g0 := part_081_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_081_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_081_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_081_3
  exact g3
end RH1E6S10
open RH1E6S10 in
theorem solution : RS5.BandZeros ((42267500700 : ℝ) / 65536) ((42303755643 : ℝ) / 65536) 1016 := by
  apply RH1E6S10.group_081 <;> assumption
