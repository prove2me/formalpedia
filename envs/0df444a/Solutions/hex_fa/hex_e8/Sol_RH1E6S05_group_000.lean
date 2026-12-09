-- Prove2me | solution 1 for RH1E6S05.group_000
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T12:15:39.72718+00:00
-- url     : https://prove2.me/submissions/86bd44f7-76bd-4293-991d-de2142756a0d

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_eb.hex_15.Thm_RH1E6S05_part_000_0
import Theorems.hex_2a.hex_27.Thm_RH1E6S05_part_000_1
import Theorems.hex_a9.hex_81.Thm_RH1E6S05_part_000_2
import Theorems.hex_72.hex_18.Thm_RH1E6S05_part_000_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S05

theorem group_000 : RS5.BandZeros ((22937600000 : ℝ) / 65536) ((22975882715 : ℝ) / 65536) 1016 := by
  have g0 := part_000_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_000_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_000_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_000_3
  exact g3
end RH1E6S05
open RH1E6S05 in
theorem solution : RS5.BandZeros ((22937600000 : ℝ) / 65536) ((22975882715 : ℝ) / 65536) 1016 := by
  apply RH1E6S05.group_000 <;> assumption
