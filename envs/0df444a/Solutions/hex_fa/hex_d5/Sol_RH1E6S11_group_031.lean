-- Prove2me | solution 1 for RH1E6S11.group_031
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T04:42:11.908145+00:00
-- url     : https://prove2.me/submissions/0de6645f-55f2-4e8c-ad23-0a8167746588

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_e6.hex_34.Thm_RH1E6S11_part_031_0
import Theorems.hex_bc.hex_04.Thm_RH1E6S11_part_031_1
import Theorems.hex_58.hex_21.Thm_RH1E6S11_part_031_2
import Theorems.hex_1e.hex_32.Thm_RH1E6S11_part_031_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S11

theorem group_031 : RS5.BandZeros ((43720323332 : ℝ) / 65536) ((43756454668 : ℝ) / 65536) 1016 := by
  have g0 := part_031_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_031_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_031_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_031_3
  exact g3
end RH1E6S11
open RH1E6S11 in
theorem solution : RS5.BandZeros ((43720323332 : ℝ) / 65536) ((43756454668 : ℝ) / 65536) 1016 := by
  apply RH1E6S11.group_031 <;> assumption
