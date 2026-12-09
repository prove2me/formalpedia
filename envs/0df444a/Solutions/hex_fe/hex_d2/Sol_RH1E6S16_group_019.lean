-- Prove2me | solution 1 for RH1E6S16.group_019
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T15:20:26.969893+00:00
-- url     : https://prove2.me/submissions/473b662d-533e-4dc9-b0a7-84ff6b0d7ae4

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_75.hex_34.Thm_RH1E6S16_part_019_0
import Theorems.hex_95.hex_91.Thm_RH1E6S16_part_019_1
import Theorems.hex_ce.hex_93.Thm_RH1E6S16_part_019_2
import Theorems.hex_13.hex_a5.Thm_RH1E6S16_part_019_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S16

theorem group_019 : RS5.BandZeros ((59651615895 : ℝ) / 65536) ((59686802921 : ℝ) / 65536) 1016 := by
  have g0 := part_019_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_019_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_019_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_019_3
  exact g3
end RH1E6S16
open RH1E6S16 in
theorem solution : RS5.BandZeros ((59651615895 : ℝ) / 65536) ((59686802921 : ℝ) / 65536) 1016 := by
  apply RH1E6S16.group_019 <;> assumption
