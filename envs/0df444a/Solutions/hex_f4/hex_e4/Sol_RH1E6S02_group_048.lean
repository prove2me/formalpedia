-- Prove2me | solution 1 for RH1E6S02.group_048
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T03:58:48.400749+00:00
-- url     : https://prove2.me/submissions/67cf0eda-6b58-450a-ba15-986e91462bfe

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_08.hex_e1.Thm_RH1E6S02_part_048_0
import Theorems.hex_1a.hex_0e.Thm_RH1E6S02_part_048_1
import Theorems.hex_27.hex_22.Thm_RH1E6S02_part_048_2
import Theorems.hex_c1.hex_93.Thm_RH1E6S02_part_048_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S02

theorem group_048 : RS5.BandZeros ((15031033767 : ℝ) / 65536) ((15070861527 : ℝ) / 65536) 1016 := by
  have g0 := part_048_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_048_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_048_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_048_3
  exact g3
end RH1E6S02
open RH1E6S02 in
theorem solution : RS5.BandZeros ((15031033767 : ℝ) / 65536) ((15070861527 : ℝ) / 65536) 1016 := by
  apply RH1E6S02.group_048 <;> assumption
