-- Prove2me | solution 1 for RH1E6S09.group_036
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T10:04:21.932819+00:00
-- url     : https://prove2.me/submissions/e9ab46a6-998b-49c7-8e5c-29daa6e1820e

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_ce.hex_8f.Thm_RH1E6S09_part_036_0
import Theorems.hex_8f.hex_a3.Thm_RH1E6S09_part_036_1
import Theorems.hex_09.hex_0c.Thm_RH1E6S09_part_036_2
import Theorems.hex_65.hex_04.Thm_RH1E6S09_part_036_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S09

theorem group_036 : RS5.BandZeros ((37366174253 : ℝ) / 65536) ((37402809109 : ℝ) / 65536) 1016 := by
  have g0 := part_036_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_036_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_036_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_036_3
  exact g3
end RH1E6S09
open RH1E6S09 in
theorem solution : RS5.BandZeros ((37366174253 : ℝ) / 65536) ((37402809109 : ℝ) / 65536) 1016 := by
  apply RH1E6S09.group_036 <;> assumption
