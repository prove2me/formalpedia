-- Prove2me | solution 1 for RH1E6S17.group_084
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T00:31:02.707947+00:00
-- url     : https://prove2.me/submissions/bbecefbe-6d35-4679-a7e0-eade954bc647

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_4e.hex_00.Thm_RH1E6S17_part_084_0
import Theorems.hex_e1.hex_ec.Thm_RH1E6S17_part_084_1
import Theorems.hex_5e.hex_0c.Thm_RH1E6S17_part_084_2
import Theorems.hex_f4.hex_50.Thm_RH1E6S17_part_084_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S17

theorem group_084 : RS5.BandZeros ((65200099899 : ℝ) / 65536) ((65235042814 : ℝ) / 65536) 1016 := by
  have g0 := part_084_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_084_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_084_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_084_3
  exact g3
end RH1E6S17
open RH1E6S17 in
theorem solution : RS5.BandZeros ((65200099899 : ℝ) / 65536) ((65235042814 : ℝ) / 65536) 1016 := by
  apply RH1E6S17.group_084 <;> assumption
