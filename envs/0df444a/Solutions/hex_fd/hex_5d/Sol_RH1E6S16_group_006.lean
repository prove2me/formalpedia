-- Prove2me | solution 1 for RH1E6S16.group_006
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T14:26:36.392804+00:00
-- url     : https://prove2.me/submissions/2507990c-58a1-4b65-b4a1-9597971f8b07

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_e5.hex_14.Thm_RH1E6S16_part_006_0
import Theorems.hex_2f.hex_f6.Thm_RH1E6S16_part_006_1
import Theorems.hex_b4.hex_b1.Thm_RH1E6S16_part_006_2
import Theorems.hex_31.hex_04.Thm_RH1E6S16_part_006_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S16

theorem group_006 : RS5.BandZeros ((59193793796 : ℝ) / 65536) ((59229026937 : ℝ) / 65536) 1016 := by
  have g0 := part_006_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_006_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_006_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_006_3
  exact g3
end RH1E6S16
open RH1E6S16 in
theorem solution : RS5.BandZeros ((59193793796 : ℝ) / 65536) ((59229026937 : ℝ) / 65536) 1016 := by
  apply RH1E6S16.group_006 <;> assumption
