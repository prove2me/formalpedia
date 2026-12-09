-- Prove2me | solution 1 for RH1E6S14.group_086
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T07:37:27.582774+00:00
-- url     : https://prove2.me/submissions/e997fe10-8cd1-4b3c-bdbf-bc2937293349

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_3a.hex_14.Thm_RH1E6S14_part_086_0
import Theorems.hex_fe.hex_d1.Thm_RH1E6S14_part_086_1
import Theorems.hex_87.hex_ae.Thm_RH1E6S14_part_086_2
import Theorems.hex_4d.hex_4c.Thm_RH1E6S14_part_086_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S14

theorem group_086 : RS5.BandZeros ((55482271101 : ℝ) / 65536) ((55517680653 : ℝ) / 65536) 1016 := by
  have g0 := part_086_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_086_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_086_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_086_3
  exact g3
end RH1E6S14
open RH1E6S14 in
theorem solution : RS5.BandZeros ((55482271101 : ℝ) / 65536) ((55517680653 : ℝ) / 65536) 1016 := by
  apply RH1E6S14.group_086 <;> assumption
