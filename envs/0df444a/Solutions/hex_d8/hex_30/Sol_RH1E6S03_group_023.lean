-- Prove2me | solution 1 for RH1E6S03.group_023
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T06:15:29.869967+00:00
-- url     : https://prove2.me/submissions/f7d96259-5635-4f0d-a318-07e48406b755

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_41.hex_40.Thm_RH1E6S03_part_023_0
import Theorems.hex_e9.hex_9c.Thm_RH1E6S03_part_023_1
import Theorems.hex_89.hex_d9.Thm_RH1E6S03_part_023_2
import Theorems.hex_61.hex_be.Thm_RH1E6S03_part_023_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S03

theorem group_023 : RS5.BandZeros ((17290182765 : ℝ) / 65536) ((17329479319 : ℝ) / 65536) 1016 := by
  have g0 := part_023_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_023_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_023_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_023_3
  exact g3
end RH1E6S03
open RH1E6S03 in
theorem solution : RS5.BandZeros ((17290182765 : ℝ) / 65536) ((17329479319 : ℝ) / 65536) 1016 := by
  apply RH1E6S03.group_023 <;> assumption
