-- Prove2me | solution 1 for RH1E6S08.group_076
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T07:44:57.982759+00:00
-- url     : https://prove2.me/submissions/ee854b67-3fc8-4be0-87ff-e228805febd9

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_e6.hex_71.Thm_RH1E6S08_part_076_0
import Theorems.hex_2a.hex_51.Thm_RH1E6S08_part_076_1
import Theorems.hex_b0.hex_d6.Thm_RH1E6S08_part_076_2
import Theorems.hex_f4.hex_e5.Thm_RH1E6S08_part_076_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S08

theorem group_076 : RS5.BandZeros ((35575299089 : ℝ) / 65536) ((35612104283 : ℝ) / 65536) 1016 := by
  have g0 := part_076_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_076_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_076_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_076_3
  exact g3
end RH1E6S08
open RH1E6S08 in
theorem solution : RS5.BandZeros ((35575299089 : ℝ) / 65536) ((35612104283 : ℝ) / 65536) 1016 := by
  apply RH1E6S08.group_076 <;> assumption
