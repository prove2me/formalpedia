-- Prove2me | solution 1 for RH1E6S17.group_085
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T00:31:04.163848+00:00
-- url     : https://prove2.me/submissions/395bd071-3bd4-4548-98d3-0aa57ae3c23d

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_62.hex_b3.Thm_RH1E6S17_part_085_0
import Theorems.hex_f1.hex_8e.Thm_RH1E6S17_part_085_1
import Theorems.hex_c8.hex_41.Thm_RH1E6S17_part_085_2
import Theorems.hex_a0.hex_19.Thm_RH1E6S17_part_085_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S17

theorem group_085 : RS5.BandZeros ((65235042814 : ℝ) / 65536) ((65269984166 : ℝ) / 65536) 1016 := by
  have g0 := part_085_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_085_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_085_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_085_3
  exact g3
end RH1E6S17
open RH1E6S17 in
theorem solution : RS5.BandZeros ((65235042814 : ℝ) / 65536) ((65269984166 : ℝ) / 65536) 1016 := by
  apply RH1E6S17.group_085 <;> assumption
