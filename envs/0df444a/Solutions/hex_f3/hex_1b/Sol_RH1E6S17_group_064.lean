-- Prove2me | solution 1 for RH1E6S17.group_064
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T23:26:58.432167+00:00
-- url     : https://prove2.me/submissions/e75953ea-4ed8-452e-a797-25c24ad6556e

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_17.hex_ca.Thm_RH1E6S17_part_064_0
import Theorems.hex_4f.hex_47.Thm_RH1E6S17_part_064_1
import Theorems.hex_0a.hex_25.Thm_RH1E6S17_part_064_2
import Theorems.hex_30.hex_30.Thm_RH1E6S17_part_064_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S17

theorem group_064 : RS5.BandZeros ((64500911710 : ℝ) / 65536) ((64535894716 : ℝ) / 65536) 1016 := by
  have g0 := part_064_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_064_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_064_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_064_3
  exact g3
end RH1E6S17
open RH1E6S17 in
theorem solution : RS5.BandZeros ((64500911710 : ℝ) / 65536) ((64535894716 : ℝ) / 65536) 1016 := by
  apply RH1E6S17.group_064 <;> assumption
