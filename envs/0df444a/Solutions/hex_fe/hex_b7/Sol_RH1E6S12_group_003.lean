-- Prove2me | solution 1 for RH1E6S12.group_003
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T07:48:09.434558+00:00
-- url     : https://prove2.me/submissions/0f2a1289-47a4-4611-85a4-6d4d32f28a0b

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_f9.hex_a3.Thm_RH1E6S12_part_003_0
import Theorems.hex_62.hex_a6.Thm_RH1E6S12_part_003_1
import Theorems.hex_12.hex_77.Thm_RH1E6S12_part_003_2
import Theorems.hex_c5.hex_36.Thm_RH1E6S12_part_003_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S12

theorem group_003 : RS5.BandZeros ((45983212967 : ℝ) / 65536) ((46019184141 : ℝ) / 65536) 1016 := by
  have g0 := part_003_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_003_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_003_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_003_3
  exact g3
end RH1E6S12
open RH1E6S12 in
theorem solution : RS5.BandZeros ((45983212967 : ℝ) / 65536) ((46019184141 : ℝ) / 65536) 1016 := by
  apply RH1E6S12.group_003 <;> assumption
