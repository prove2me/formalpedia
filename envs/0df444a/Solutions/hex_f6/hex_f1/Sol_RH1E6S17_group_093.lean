-- Prove2me | solution 1 for RH1E6S17.group_093
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T00:56:50.94461+00:00
-- url     : https://prove2.me/submissions/15ee413f-9196-48e6-8eb3-c98e75edee29

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_f3.hex_f7.Thm_RH1E6S17_part_093_0
import Theorems.hex_58.hex_3f.Thm_RH1E6S17_part_093_1
import Theorems.hex_30.hex_cb.Thm_RH1E6S17_part_093_2
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S17

theorem group_093 : RS5.BandZeros ((65514529945 : ℝ) / 65536) ((65536000000 : ℝ) / 65536) 625 := by
  have g0 := part_093_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_093_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_093_2
  exact g2
end RH1E6S17
open RH1E6S17 in
theorem solution : RS5.BandZeros ((65514529945 : ℝ) / 65536) ((65536000000 : ℝ) / 65536) 625 := by
  apply RH1E6S17.group_093 <;> assumption
