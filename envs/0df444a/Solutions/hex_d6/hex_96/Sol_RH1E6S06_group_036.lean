-- Prove2me | solution 1 for RH1E6S06.group_036
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T18:55:05.723449+00:00
-- url     : https://prove2.me/submissions/3e0849f4-0202-432b-a553-c7c180a29f3d

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_4f.hex_36.Thm_RH1E6S06_part_036_0
import Theorems.hex_84.hex_fb.Thm_RH1E6S06_part_036_1
import Theorems.hex_ba.hex_ab.Thm_RH1E6S06_part_036_2
import Theorems.hex_52.hex_99.Thm_RH1E6S06_part_036_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S06

theorem group_036 : RS5.BandZeros ((27572863436 : ℝ) / 65536) ((27610520520 : ℝ) / 65536) 1016 := by
  have g0 := part_036_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_036_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_036_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_036_3
  exact g3
end RH1E6S06
open RH1E6S06 in
theorem solution : RS5.BandZeros ((27572863436 : ℝ) / 65536) ((27610520520 : ℝ) / 65536) 1016 := by
  apply RH1E6S06.group_036 <;> assumption
