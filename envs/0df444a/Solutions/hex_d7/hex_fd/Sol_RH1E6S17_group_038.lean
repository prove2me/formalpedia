-- Prove2me | solution 1 for RH1E6S17.group_038
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T22:00:38.338254+00:00
-- url     : https://prove2.me/submissions/06a875cf-01ed-4f73-9ae0-1a4044c74fa8

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_ed.hex_e2.Thm_RH1E6S17_part_038_0
import Theorems.hex_48.hex_89.Thm_RH1E6S17_part_038_1
import Theorems.hex_54.hex_fe.Thm_RH1E6S17_part_038_2
import Theorems.hex_c0.hex_69.Thm_RH1E6S17_part_038_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S17

theorem group_038 : RS5.BandZeros ((63591009006 : ℝ) / 65536) ((63626016367 : ℝ) / 65536) 1016 := by
  have g0 := part_038_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_038_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_038_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_038_3
  exact g3
end RH1E6S17
open RH1E6S17 in
theorem solution : RS5.BandZeros ((63591009006 : ℝ) / 65536) ((63626016367 : ℝ) / 65536) 1016 := by
  apply RH1E6S17.group_038 <;> assumption
