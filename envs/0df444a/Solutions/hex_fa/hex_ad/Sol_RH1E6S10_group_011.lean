-- Prove2me | solution 1 for RH1E6S10.group_011
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T18:12:49.373256+00:00
-- url     : https://prove2.me/submissions/b46adeb0-5f93-4d31-b78b-d7a13ebdefe8

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_00.hex_61.Thm_RH1E6S10_part_011_0
import Theorems.hex_b1.hex_09.Thm_RH1E6S10_part_011_1
import Theorems.hex_32.hex_d6.Thm_RH1E6S10_part_011_2
import Theorems.hex_e4.hex_2e.Thm_RH1E6S10_part_011_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S10

theorem group_011 : RS5.BandZeros ((39722775509 : ℝ) / 65536) ((39759226500 : ℝ) / 65536) 1016 := by
  have g0 := part_011_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_011_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_011_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_011_3
  exact g3
end RH1E6S10
open RH1E6S10 in
theorem solution : RS5.BandZeros ((39722775509 : ℝ) / 65536) ((39759226500 : ℝ) / 65536) 1016 := by
  apply RH1E6S10.group_011 <;> assumption
