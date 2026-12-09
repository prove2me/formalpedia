-- Prove2me | solution 1 for RH1E6S15.group_070
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T12:36:27.582044+00:00
-- url     : https://prove2.me/submissions/b9816df9-f569-4b0f-88bb-f1543d8959e0

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_08.hex_49.Thm_RH1E6S15_part_070_0
import Theorems.hex_26.hex_91.Thm_RH1E6S15_part_070_1
import Theorems.hex_69.hex_01.Thm_RH1E6S15_part_070_2
import Theorems.hex_3e.hex_fe.Thm_RH1E6S15_part_070_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S15

theorem group_070 : RS5.BandZeros ((58179618398 : ℝ) / 65536) ((58214911522 : ℝ) / 65536) 1016 := by
  have g0 := part_070_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_070_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_070_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_070_3
  exact g3
end RH1E6S15
open RH1E6S15 in
theorem solution : RS5.BandZeros ((58179618398 : ℝ) / 65536) ((58214911522 : ℝ) / 65536) 1016 := by
  apply RH1E6S15.group_070 <;> assumption
