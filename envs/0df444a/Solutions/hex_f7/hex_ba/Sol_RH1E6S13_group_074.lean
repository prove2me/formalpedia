-- Prove2me | solution 1 for RH1E6S13.group_074
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T01:33:15.936897+00:00
-- url     : https://prove2.me/submissions/b2a02652-a8bc-42f4-ae51-4312a1ee1822

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_62.hex_eb.Thm_RH1E6S13_part_074_0
import Theorems.hex_ae.hex_0f.Thm_RH1E6S13_part_074_1
import Theorems.hex_41.hex_19.Thm_RH1E6S13_part_074_2
import Theorems.hex_b2.hex_37.Thm_RH1E6S13_part_074_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S13

theorem group_074 : RS5.BandZeros ((51794377484 : ℝ) / 65536) ((51830005123 : ℝ) / 65536) 1016 := by
  have g0 := part_074_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_074_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_074_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_074_3
  exact g3
end RH1E6S13
open RH1E6S13 in
theorem solution : RS5.BandZeros ((51794377484 : ℝ) / 65536) ((51830005123 : ℝ) / 65536) 1016 := by
  apply RH1E6S13.group_074 <;> assumption
