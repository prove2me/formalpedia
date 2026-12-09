-- Prove2me | solution 1 for RH1E6S17.group_068
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T23:42:57.425043+00:00
-- url     : https://prove2.me/submissions/4da77f9b-24ca-423e-ade4-3d9f11132d9f

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_7c.hex_8e.Thm_RH1E6S17_part_068_0
import Theorems.hex_bc.hex_0f.Thm_RH1E6S17_part_068_1
import Theorems.hex_56.hex_29.Thm_RH1E6S17_part_068_2
import Theorems.hex_37.hex_7e.Thm_RH1E6S17_part_068_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S17

theorem group_068 : RS5.BandZeros ((64640791205 : ℝ) / 65536) ((64675759275 : ℝ) / 65536) 1016 := by
  have g0 := part_068_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_068_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_068_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_068_3
  exact g3
end RH1E6S17
open RH1E6S17 in
theorem solution : RS5.BandZeros ((64640791205 : ℝ) / 65536) ((64675759275 : ℝ) / 65536) 1016 := by
  apply RH1E6S17.group_068 <;> assumption
