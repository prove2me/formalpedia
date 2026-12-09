-- Prove2me | solution 1 for RH1E6S11.group_017
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T03:59:52.4547+00:00
-- url     : https://prove2.me/submissions/28e95e8a-8c4e-4dc2-a718-d75e8400d396

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_98.hex_b2.Thm_RH1E6S11_part_017_0
import Theorems.hex_bd.hex_ec.Thm_RH1E6S11_part_017_1
import Theorems.hex_62.hex_38.Thm_RH1E6S11_part_017_2
import Theorems.hex_97.hex_15.Thm_RH1E6S11_part_017_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S11

theorem group_017 : RS5.BandZeros ((43213945342 : ℝ) / 65536) ((43250130875 : ℝ) / 65536) 1016 := by
  have g0 := part_017_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_017_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_017_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_017_3
  exact g3
end RH1E6S11
open RH1E6S11 in
theorem solution : RS5.BandZeros ((43213945342 : ℝ) / 65536) ((43250130875 : ℝ) / 65536) 1016 := by
  apply RH1E6S11.group_017 <;> assumption
