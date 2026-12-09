-- Prove2me | solution 1 for RH1E6S12.group_017
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T08:25:47.190431+00:00
-- url     : https://prove2.me/submissions/44cc18ee-78bf-4a56-9f84-1eedeeb191c2

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_81.hex_65.Thm_RH1E6S12_part_017_0
import Theorems.hex_d2.hex_2c.Thm_RH1E6S12_part_017_1
import Theorems.hex_64.hex_05.Thm_RH1E6S12_part_017_2
import Theorems.hex_33.hex_64.Thm_RH1E6S12_part_017_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S12

theorem group_017 : RS5.BandZeros ((46486884654 : ℝ) / 65536) ((46522848094 : ℝ) / 65536) 1016 := by
  have g0 := part_017_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_017_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_017_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_017_3
  exact g3
end RH1E6S12
open RH1E6S12 in
theorem solution : RS5.BandZeros ((46486884654 : ℝ) / 65536) ((46522848094 : ℝ) / 65536) 1016 := by
  apply RH1E6S12.group_017 <;> assumption
