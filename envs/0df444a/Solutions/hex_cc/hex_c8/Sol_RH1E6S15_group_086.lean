-- Prove2me | solution 1 for RH1E6S15.group_086
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T13:35:38.886799+00:00
-- url     : https://prove2.me/submissions/2de50d9c-9932-4c16-9ce5-7c292a7a4fa9

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_83.hex_51.Thm_RH1E6S15_part_086_0
import Theorems.hex_b3.hex_bb.Thm_RH1E6S15_part_086_1
import Theorems.hex_80.hex_b7.Thm_RH1E6S15_part_086_2
import Theorems.hex_26.hex_4e.Thm_RH1E6S15_part_086_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S15

theorem group_086 : RS5.BandZeros ((58743871006 : ℝ) / 65536) ((58779118826 : ℝ) / 65536) 1016 := by
  have g0 := part_086_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_086_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_086_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_086_3
  exact g3
end RH1E6S15
open RH1E6S15 in
theorem solution : RS5.BandZeros ((58743871006 : ℝ) / 65536) ((58779118826 : ℝ) / 65536) 1016 := by
  apply RH1E6S15.group_086 <;> assumption
