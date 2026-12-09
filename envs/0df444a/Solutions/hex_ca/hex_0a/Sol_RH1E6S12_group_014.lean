-- Prove2me | solution 1 for RH1E6S12.group_014
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T08:17:03.805805+00:00
-- url     : https://prove2.me/submissions/03b4b02d-c6e7-462e-a0f0-1a69f0f8fb14

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_52.hex_e2.Thm_RH1E6S12_part_014_0
import Theorems.hex_85.hex_00.Thm_RH1E6S12_part_014_1
import Theorems.hex_29.hex_40.Thm_RH1E6S12_part_014_2
import Theorems.hex_a8.hex_da.Thm_RH1E6S12_part_014_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S12

theorem group_014 : RS5.BandZeros ((46378982200 : ℝ) / 65536) ((46414948764 : ℝ) / 65536) 1016 := by
  have g0 := part_014_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_014_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_014_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_014_3
  exact g3
end RH1E6S12
open RH1E6S12 in
theorem solution : RS5.BandZeros ((46378982200 : ℝ) / 65536) ((46414948764 : ℝ) / 65536) 1016 := by
  apply RH1E6S12.group_014 <;> assumption
