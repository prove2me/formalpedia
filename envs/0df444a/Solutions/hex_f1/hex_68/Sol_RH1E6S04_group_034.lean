-- Prove2me | solution 1 for RH1E6S04.group_034
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T09:47:48.002192+00:00
-- url     : https://prove2.me/submissions/84e170a9-b4aa-41d0-9a7d-da8298efb1b1

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_77.hex_ec.Thm_RH1E6S04_part_034_0
import Theorems.hex_89.hex_b5.Thm_RH1E6S04_part_034_1
import Theorems.hex_16.hex_72.Thm_RH1E6S04_part_034_2
import Theorems.hex_a9.hex_7c.Thm_RH1E6S04_part_034_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S04

theorem group_034 : RS5.BandZeros ((20977086037 : ℝ) / 65536) ((21015692121 : ℝ) / 65536) 1016 := by
  have g0 := part_034_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_034_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_034_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_034_3
  exact g3
end RH1E6S04
open RH1E6S04 in
theorem solution : RS5.BandZeros ((20977086037 : ℝ) / 65536) ((21015692121 : ℝ) / 65536) 1016 := by
  apply RH1E6S04.group_034 <;> assumption
