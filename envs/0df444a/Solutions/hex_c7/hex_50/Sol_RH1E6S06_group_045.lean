-- Prove2me | solution 1 for RH1E6S06.group_045
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T19:18:36.477609+00:00
-- url     : https://prove2.me/submissions/ecbfd2a7-6e69-4e47-8bda-49e639dce788

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_20.hex_5e.Thm_RH1E6S06_part_045_0
import Theorems.hex_83.hex_af.Thm_RH1E6S06_part_045_1
import Theorems.hex_9f.hex_38.Thm_RH1E6S06_part_045_2
import Theorems.hex_67.hex_48.Thm_RH1E6S06_part_045_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S06

theorem group_045 : RS5.BandZeros ((27911528221 : ℝ) / 65536) ((27949161023 : ℝ) / 65536) 1016 := by
  have g0 := part_045_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_045_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_045_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_045_3
  exact g3
end RH1E6S06
open RH1E6S06 in
theorem solution : RS5.BandZeros ((27911528221 : ℝ) / 65536) ((27949161023 : ℝ) / 65536) 1016 := by
  apply RH1E6S06.group_045 <;> assumption
