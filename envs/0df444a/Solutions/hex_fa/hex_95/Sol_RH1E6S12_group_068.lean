-- Prove2me | solution 1 for RH1E6S12.group_068
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T16:47:09.46281+00:00
-- url     : https://prove2.me/submissions/1e10faec-7662-410d-878a-1a24470aa950

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_33.hex_79.Thm_RH1E6S12_part_068_0
import Theorems.hex_29.hex_8a.Thm_RH1E6S12_part_068_1
import Theorems.hex_d4.hex_18.Thm_RH1E6S12_part_068_2
import Theorems.hex_aa.hex_1b.Thm_RH1E6S12_part_068_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S12

theorem group_068 : RS5.BandZeros ((48317771192 : ℝ) / 65536) ((48353614254 : ℝ) / 65536) 1016 := by
  have g0 := part_068_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_068_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_068_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_068_3
  exact g3
end RH1E6S12
open RH1E6S12 in
theorem solution : RS5.BandZeros ((48317771192 : ℝ) / 65536) ((48353614254 : ℝ) / 65536) 1016 := by
  apply RH1E6S12.group_068 <;> assumption
