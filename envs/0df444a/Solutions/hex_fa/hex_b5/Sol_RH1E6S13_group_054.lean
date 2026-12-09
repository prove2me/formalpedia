-- Prove2me | solution 1 for RH1E6S13.group_054
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T00:19:42.874811+00:00
-- url     : https://prove2.me/submissions/d8901a48-0e91-4ff8-89c5-ff8c98f250c5

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_2d.hex_36.Thm_RH1E6S13_part_054_0
import Theorems.hex_82.hex_28.Thm_RH1E6S13_part_054_1
import Theorems.hex_a8.hex_1a.Thm_RH1E6S13_part_054_2
import Theorems.hex_4f.hex_ce.Thm_RH1E6S13_part_054_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S13

theorem group_054 : RS5.BandZeros ((51081375195 : ℝ) / 65536) ((51117044925 : ℝ) / 65536) 1016 := by
  have g0 := part_054_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_054_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_054_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_054_3
  exact g3
end RH1E6S13
open RH1E6S13 in
theorem solution : RS5.BandZeros ((51081375195 : ℝ) / 65536) ((51117044925 : ℝ) / 65536) 1016 := by
  apply RH1E6S13.group_054 <;> assumption
