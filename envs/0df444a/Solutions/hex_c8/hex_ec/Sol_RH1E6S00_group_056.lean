-- Prove2me | solution 1 for RH1E6S00.group_056
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-19T22:45:21.622524+00:00
-- url     : https://prove2.me/submissions/2ad5b8e7-e926-4065-88fa-7105fb0bd74e

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_d3.hex_e2.Thm_RH1E6S00_part_056_0
import Theorems.hex_08.hex_ce.Thm_RH1E6S00_part_056_1
import Theorems.hex_23.hex_8e.Thm_RH1E6S00_part_056_2
import Theorems.hex_46.hex_70.Thm_RH1E6S00_part_056_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S00

theorem group_056 : RS5.BandZeros ((8935025564 : ℝ) / 65536) ((8976914863 : ℝ) / 65536) 1016 := by
  have g0 := part_056_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_056_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_056_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_056_3
  exact g3
end RH1E6S00
open RH1E6S00 in
theorem solution : RS5.BandZeros ((8935025564 : ℝ) / 65536) ((8976914863 : ℝ) / 65536) 1016 := by
  apply RH1E6S00.group_056 <;> assumption
