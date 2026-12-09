-- Prove2me | solution 1 for RH1E6S16.group_058
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T17:50:17.834972+00:00
-- url     : https://prove2.me/submissions/2fad641d-751c-4ae2-ad75-35c2213ca32a

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_72.hex_ea.Thm_RH1E6S16_part_058_0
import Theorems.hex_d6.hex_42.Thm_RH1E6S16_part_058_1
import Theorems.hex_e5.hex_d0.Thm_RH1E6S16_part_058_2
import Theorems.hex_dc.hex_40.Thm_RH1E6S16_part_058_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S16

theorem group_058 : RS5.BandZeros ((61023285304 : ℝ) / 65536) ((61058428788 : ℝ) / 65536) 1016 := by
  have g0 := part_058_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_058_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_058_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_058_3
  exact g3
end RH1E6S16
open RH1E6S16 in
theorem solution : RS5.BandZeros ((61023285304 : ℝ) / 65536) ((61058428788 : ℝ) / 65536) 1016 := by
  apply RH1E6S16.group_058 <;> assumption
