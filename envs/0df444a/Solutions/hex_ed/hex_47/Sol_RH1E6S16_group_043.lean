-- Prove2me | solution 1 for RH1E6S16.group_043
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T16:49:10.757242+00:00
-- url     : https://prove2.me/submissions/1e3105f9-527c-4ebd-ae72-a0176e573c59

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_ae.hex_81.Thm_RH1E6S16_part_043_0
import Theorems.hex_29.hex_72.Thm_RH1E6S16_part_043_1
import Theorems.hex_8f.hex_22.Thm_RH1E6S16_part_043_2
import Theorems.hex_70.hex_14.Thm_RH1E6S16_part_043_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S16

theorem group_043 : RS5.BandZeros ((60496030993 : ℝ) / 65536) ((60531195690 : ℝ) / 65536) 1016 := by
  have g0 := part_043_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_043_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_043_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_043_3
  exact g3
end RH1E6S16
open RH1E6S16 in
theorem solution : RS5.BandZeros ((60496030993 : ℝ) / 65536) ((60531195690 : ℝ) / 65536) 1016 := by
  apply RH1E6S16.group_043 <;> assumption
