-- Prove2me | solution 1 for RH1E6S00.group_054
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-19T22:43:02.051411+00:00
-- url     : https://prove2.me/submissions/6d56f27d-0100-4315-96a0-19818fce9be8

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_7e.hex_ee.Thm_RH1E6S00_part_054_0
import Theorems.hex_30.hex_bd.Thm_RH1E6S00_part_054_1
import Theorems.hex_b9.hex_fe.Thm_RH1E6S00_part_054_2
import Theorems.hex_52.hex_69.Thm_RH1E6S00_part_054_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S00

theorem group_054 : RS5.BandZeros ((8851198133 : ℝ) / 65536) ((8893106273 : ℝ) / 65536) 1016 := by
  have g0 := part_054_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_054_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_054_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_054_3
  exact g3
end RH1E6S00
open RH1E6S00 in
theorem solution : RS5.BandZeros ((8851198133 : ℝ) / 65536) ((8893106273 : ℝ) / 65536) 1016 := by
  apply RH1E6S00.group_054 <;> assumption
