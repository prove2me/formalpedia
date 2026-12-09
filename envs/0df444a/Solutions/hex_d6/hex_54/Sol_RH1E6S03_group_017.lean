-- Prove2me | solution 1 for RH1E6S03.group_017
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T06:00:48.829974+00:00
-- url     : https://prove2.me/submissions/37fec195-713a-4adf-9697-3796824f9afd

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_2c.hex_b5.Thm_RH1E6S03_part_017_0
import Theorems.hex_f6.hex_89.Thm_RH1E6S03_part_017_1
import Theorems.hex_04.hex_2a.Thm_RH1E6S03_part_017_2
import Theorems.hex_f7.hex_c6.Thm_RH1E6S03_part_017_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S03

theorem group_017 : RS5.BandZeros ((17054226351 : ℝ) / 65536) ((17093563945 : ℝ) / 65536) 1016 := by
  have g0 := part_017_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_017_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_017_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_017_3
  exact g3
end RH1E6S03
open RH1E6S03 in
theorem solution : RS5.BandZeros ((17054226351 : ℝ) / 65536) ((17093563945 : ℝ) / 65536) 1016 := by
  apply RH1E6S03.group_017 <;> assumption
