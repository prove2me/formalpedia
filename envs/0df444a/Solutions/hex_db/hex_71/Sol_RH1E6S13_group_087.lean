-- Prove2me | solution 1 for RH1E6S13.group_087
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T02:19:33.690161+00:00
-- url     : https://prove2.me/submissions/1c01c069-40c4-4d43-9347-8ceadb94eed7

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_81.hex_fe.Thm_RH1E6S13_part_087_0
import Theorems.hex_fa.hex_78.Thm_RH1E6S13_part_087_1
import Theorems.hex_56.hex_3b.Thm_RH1E6S13_part_087_2
import Theorems.hex_25.hex_76.Thm_RH1E6S13_part_087_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S13

theorem group_087 : RS5.BandZeros ((52257365884 : ℝ) / 65536) ((52292975313 : ℝ) / 65536) 1016 := by
  have g0 := part_087_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_087_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_087_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_087_3
  exact g3
end RH1E6S13
open RH1E6S13 in
theorem solution : RS5.BandZeros ((52257365884 : ℝ) / 65536) ((52292975313 : ℝ) / 65536) 1016 := by
  apply RH1E6S13.group_087 <;> assumption
