-- Prove2me | solution 1 for RH1E6S03.group_070
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T08:01:16.961695+00:00
-- url     : https://prove2.me/submissions/f3bbf0f1-54e2-4c29-a059-d12c932df64e

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_0d.hex_fc.Thm_RH1E6S03_part_070_0
import Theorems.hex_a1.hex_86.Thm_RH1E6S03_part_070_1
import Theorems.hex_66.hex_1e.Thm_RH1E6S03_part_070_2
import Theorems.hex_37.hex_35.Thm_RH1E6S03_part_070_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S03

theorem group_070 : RS5.BandZeros ((19128466238 : ℝ) / 65536) ((19167365051 : ℝ) / 65536) 1016 := by
  have g0 := part_070_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_070_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_070_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_070_3
  exact g3
end RH1E6S03
open RH1E6S03 in
theorem solution : RS5.BandZeros ((19128466238 : ℝ) / 65536) ((19167365051 : ℝ) / 65536) 1016 := by
  apply RH1E6S03.group_070 <;> assumption
