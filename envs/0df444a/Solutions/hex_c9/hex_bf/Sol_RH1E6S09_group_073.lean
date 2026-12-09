-- Prove2me | solution 1 for RH1E6S09.group_073
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T14:54:30.502897+00:00
-- url     : https://prove2.me/submissions/a7b73d00-85f6-4719-8828-7b44b4569a70

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_59.hex_a1.Thm_RH1E6S09_part_073_0
import Theorems.hex_a6.hex_21.Thm_RH1E6S09_part_073_1
import Theorems.hex_d8.hex_ba.Thm_RH1E6S09_part_073_2
import Theorems.hex_c1.hex_87.Thm_RH1E6S09_part_073_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S09

theorem group_073 : RS5.BandZeros ((38719996674 : ℝ) / 65536) ((38756547699 : ℝ) / 65536) 1016 := by
  have g0 := part_073_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_073_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_073_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_073_3
  exact g3
end RH1E6S09
open RH1E6S09 in
theorem solution : RS5.BandZeros ((38719996674 : ℝ) / 65536) ((38756547699 : ℝ) / 65536) 1016 := by
  apply RH1E6S09.group_073 <;> assumption
