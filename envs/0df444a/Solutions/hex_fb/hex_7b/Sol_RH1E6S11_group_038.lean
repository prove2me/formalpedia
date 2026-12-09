-- Prove2me | solution 1 for RH1E6S11.group_038
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T05:02:03.891856+00:00
-- url     : https://prove2.me/submissions/71f302ca-eafe-4ef6-b15c-0257d0b9c6b8

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_49.hex_bc.Thm_RH1E6S11_part_038_0
import Theorems.hex_22.hex_b5.Thm_RH1E6S11_part_038_1
import Theorems.hex_03.hex_b6.Thm_RH1E6S11_part_038_2
import Theorems.hex_9e.hex_bf.Thm_RH1E6S11_part_038_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S11

theorem group_038 : RS5.BandZeros ((43973304225 : ℝ) / 65536) ((44009417565 : ℝ) / 65536) 1016 := by
  have g0 := part_038_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_038_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_038_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_038_3
  exact g3
end RH1E6S11
open RH1E6S11 in
theorem solution : RS5.BandZeros ((43973304225 : ℝ) / 65536) ((44009417565 : ℝ) / 65536) 1016 := by
  apply RH1E6S11.group_038 <;> assumption
