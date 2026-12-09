-- Prove2me | solution 1 for RH1E6S03.group_058
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T07:34:02.884341+00:00
-- url     : https://prove2.me/submissions/0e0ba3ce-486f-4ce1-b392-32688172e4c3

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_b0.hex_15.Thm_RH1E6S03_part_058_0
import Theorems.hex_8f.hex_18.Thm_RH1E6S03_part_058_1
import Theorems.hex_c5.hex_e0.Thm_RH1E6S03_part_058_2
import Theorems.hex_26.hex_5a.Thm_RH1E6S03_part_058_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S03

theorem group_058 : RS5.BandZeros ((18660726187 : ℝ) / 65536) ((18699733910 : ℝ) / 65536) 1016 := by
  have g0 := part_058_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_058_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_058_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_058_3
  exact g3
end RH1E6S03
open RH1E6S03 in
theorem solution : RS5.BandZeros ((18660726187 : ℝ) / 65536) ((18699733910 : ℝ) / 65536) 1016 := by
  apply RH1E6S03.group_058 <;> assumption
