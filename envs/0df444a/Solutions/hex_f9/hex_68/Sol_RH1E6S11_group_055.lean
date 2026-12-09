-- Prove2me | solution 1 for RH1E6S11.group_055
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T05:47:26.666909+00:00
-- url     : https://prove2.me/submissions/aa146122-35d3-4723-8eb8-a7e25169c0b0

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_4a.hex_12.Thm_RH1E6S11_part_055_0
import Theorems.hex_62.hex_4f.Thm_RH1E6S11_part_055_1
import Theorems.hex_f6.hex_ab.Thm_RH1E6S11_part_055_2
import Theorems.hex_9b.hex_76.Thm_RH1E6S11_part_055_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S11

theorem group_055 : RS5.BandZeros ((44587195570 : ℝ) / 65536) ((44623274620 : ℝ) / 65536) 1016 := by
  have g0 := part_055_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_055_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_055_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_055_3
  exact g3
end RH1E6S11
open RH1E6S11 in
theorem solution : RS5.BandZeros ((44587195570 : ℝ) / 65536) ((44623274620 : ℝ) / 65536) 1016 := by
  apply RH1E6S11.group_055 <;> assumption
