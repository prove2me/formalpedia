-- Prove2me | solution 1 for RH1E6S01.group_023
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T00:17:19.715056+00:00
-- url     : https://prove2.me/submissions/533263dd-36f8-48d8-95a1-c6e87fc2f9df

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_69.hex_3c.Thm_RH1E6S01_part_023_0
import Theorems.hex_6c.hex_49.Thm_RH1E6S01_part_023_1
import Theorems.hex_44.hex_b1.Thm_RH1E6S01_part_023_2
import Theorems.hex_c6.hex_c2.Thm_RH1E6S01_part_023_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S01

theorem group_023 : RS5.BandZeros ((10780548569 : ℝ) / 65536) ((10821656518 : ℝ) / 65536) 1016 := by
  have g0 := part_023_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_023_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_023_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_023_3
  exact g3
end RH1E6S01
open RH1E6S01 in
theorem solution : RS5.BandZeros ((10780548569 : ℝ) / 65536) ((10821656518 : ℝ) / 65536) 1016 := by
  apply RH1E6S01.group_023 <;> assumption
