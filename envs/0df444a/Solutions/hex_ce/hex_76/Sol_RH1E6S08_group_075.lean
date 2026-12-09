-- Prove2me | solution 1 for RH1E6S08.group_075
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T07:41:58.530718+00:00
-- url     : https://prove2.me/submissions/329b25ca-ea1f-4b06-9e2b-63c9cd698c11

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_1c.hex_82.Thm_RH1E6S08_part_075_0
import Theorems.hex_90.hex_8c.Thm_RH1E6S08_part_075_1
import Theorems.hex_b4.hex_e8.Thm_RH1E6S08_part_075_2
import Theorems.hex_32.hex_24.Thm_RH1E6S08_part_075_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S08

theorem group_075 : RS5.BandZeros ((35538484882 : ℝ) / 65536) ((35575299089 : ℝ) / 65536) 1016 := by
  have g0 := part_075_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_075_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_075_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_075_3
  exact g3
end RH1E6S08
open RH1E6S08 in
theorem solution : RS5.BandZeros ((35538484882 : ℝ) / 65536) ((35575299089 : ℝ) / 65536) 1016 := by
  apply RH1E6S08.group_075 <;> assumption
