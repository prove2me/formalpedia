-- Prove2me | solution 1 for RH1E6S09.group_080
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T15:58:39.280679+00:00
-- url     : https://prove2.me/submissions/bfa8db7c-6a37-4ef8-862a-4545b7348cd6

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_0f.hex_e5.Thm_RH1E6S09_part_080_0
import Theorems.hex_15.hex_6c.Thm_RH1E6S09_part_080_1
import Theorems.hex_db.hex_ee.Thm_RH1E6S09_part_080_2
import Theorems.hex_79.hex_e0.Thm_RH1E6S09_part_080_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S09

theorem group_080 : RS5.BandZeros ((38975661541 : ℝ) / 65536) ((39012179174 : ℝ) / 65536) 1016 := by
  have g0 := part_080_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_080_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_080_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_080_3
  exact g3
end RH1E6S09
open RH1E6S09 in
theorem solution : RS5.BandZeros ((38975661541 : ℝ) / 65536) ((39012179174 : ℝ) / 65536) 1016 := by
  apply RH1E6S09.group_080 <;> assumption
