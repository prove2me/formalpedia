-- Prove2me | solution 1 for RH1E6S08.group_004
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T04:17:26.241514+00:00
-- url     : https://prove2.me/submissions/7be18df9-e0cd-4a62-a1cd-a5b5d7a30cf3

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_66.hex_58.Thm_RH1E6S08_part_004_0
import Theorems.hex_af.hex_ce.Thm_RH1E6S08_part_004_1
import Theorems.hex_fe.hex_45.Thm_RH1E6S08_part_004_2
import Theorems.hex_f5.hex_90.Thm_RH1E6S08_part_004_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S08

theorem group_004 : RS5.BandZeros ((32916294185 : ℝ) / 65536) ((32953348649 : ℝ) / 65536) 1016 := by
  have g0 := part_004_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_004_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_004_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_004_3
  exact g3
end RH1E6S08
open RH1E6S08 in
theorem solution : RS5.BandZeros ((32916294185 : ℝ) / 65536) ((32953348649 : ℝ) / 65536) 1016 := by
  apply RH1E6S08.group_004 <;> assumption
