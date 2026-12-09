-- Prove2me | solution 1 for RH1E6S16.group_039
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T16:33:49.463583+00:00
-- url     : https://prove2.me/submissions/9de9e3be-8341-4c7e-995c-9c7054ef6faa

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_a4.hex_d0.Thm_RH1E6S16_part_039_0
import Theorems.hex_e3.hex_58.Thm_RH1E6S16_part_039_1
import Theorems.hex_74.hex_dc.Thm_RH1E6S16_part_039_2
import Theorems.hex_18.hex_ed.Thm_RH1E6S16_part_039_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S16

theorem group_039 : RS5.BandZeros ((60355381073 : ℝ) / 65536) ((60390539182 : ℝ) / 65536) 1016 := by
  have g0 := part_039_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_039_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_039_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_039_3
  exact g3
end RH1E6S16
open RH1E6S16 in
theorem solution : RS5.BandZeros ((60355381073 : ℝ) / 65536) ((60390539182 : ℝ) / 65536) 1016 := by
  apply RH1E6S16.group_039 <;> assumption
