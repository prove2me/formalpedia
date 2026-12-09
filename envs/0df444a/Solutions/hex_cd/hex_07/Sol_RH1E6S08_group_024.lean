-- Prove2me | solution 1 for RH1E6S08.group_024
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T05:12:06.347482+00:00
-- url     : https://prove2.me/submissions/63a12646-55cc-4948-8cef-c661df8ccf35

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_8b.hex_3a.Thm_RH1E6S08_part_024_0
import Theorems.hex_62.hex_c2.Thm_RH1E6S08_part_024_1
import Theorems.hex_52.hex_d8.Thm_RH1E6S08_part_024_2
import Theorems.hex_76.hex_7b.Thm_RH1E6S08_part_024_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S08

theorem group_024 : RS5.BandZeros ((33656738855 : ℝ) / 65536) ((33693738179 : ℝ) / 65536) 1016 := by
  have g0 := part_024_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_024_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_024_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_024_3
  exact g3
end RH1E6S08
open RH1E6S08 in
theorem solution : RS5.BandZeros ((33656738855 : ℝ) / 65536) ((33693738179 : ℝ) / 65536) 1016 := by
  apply RH1E6S08.group_024 <;> assumption
