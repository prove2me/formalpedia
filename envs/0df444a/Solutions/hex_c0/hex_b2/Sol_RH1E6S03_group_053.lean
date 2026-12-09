-- Prove2me | solution 1 for RH1E6S03.group_053
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T07:21:49.653546+00:00
-- url     : https://prove2.me/submissions/6ed04a87-ed6f-4426-97d3-3cd05f632a84

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_68.hex_c4.Thm_RH1E6S03_part_053_0
import Theorems.hex_02.hex_c4.Thm_RH1E6S03_part_053_1
import Theorems.hex_b7.hex_59.Thm_RH1E6S03_part_053_2
import Theorems.hex_cc.hex_b9.Thm_RH1E6S03_part_053_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S03

theorem group_053 : RS5.BandZeros ((18465534617 : ℝ) / 65536) ((18504599805 : ℝ) / 65536) 1016 := by
  have g0 := part_053_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_053_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_053_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_053_3
  exact g3
end RH1E6S03
open RH1E6S03 in
theorem solution : RS5.BandZeros ((18465534617 : ℝ) / 65536) ((18504599805 : ℝ) / 65536) 1016 := by
  apply RH1E6S03.group_053 <;> assumption
