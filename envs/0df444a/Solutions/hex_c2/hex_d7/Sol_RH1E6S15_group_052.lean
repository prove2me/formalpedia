-- Prove2me | solution 1 for RH1E6S15.group_052
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T11:13:40.954502+00:00
-- url     : https://prove2.me/submissions/636d2899-4351-4441-988a-a84eeebef7ed

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_a6.hex_02.Thm_RH1E6S15_part_052_0
import Theorems.hex_d4.hex_bc.Thm_RH1E6S15_part_052_1
import Theorems.hex_dc.hex_3a.Thm_RH1E6S15_part_052_2
import Theorems.hex_46.hex_95.Thm_RH1E6S15_part_052_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S15

theorem group_052 : RS5.BandZeros ((57544306410 : ℝ) / 65536) ((57579608245 : ℝ) / 65536) 1016 := by
  have g0 := part_052_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_052_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_052_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_052_3
  exact g3
end RH1E6S15
open RH1E6S15 in
theorem solution : RS5.BandZeros ((57544306410 : ℝ) / 65536) ((57579608245 : ℝ) / 65536) 1016 := by
  apply RH1E6S15.group_052 <;> assumption
