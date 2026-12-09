-- Prove2me | solution 1 for RH1E6S02.group_049
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T04:01:15.876957+00:00
-- url     : https://prove2.me/submissions/935ee90d-a687-42e6-9c15-86f087bd886a

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_4f.hex_80.Thm_RH1E6S02_part_049_0
import Theorems.hex_53.hex_de.Thm_RH1E6S02_part_049_1
import Theorems.hex_6f.hex_09.Thm_RH1E6S02_part_049_2
import Theorems.hex_63.hex_92.Thm_RH1E6S02_part_049_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S02

theorem group_049 : RS5.BandZeros ((15070861527 : ℝ) / 65536) ((15110679513 : ℝ) / 65536) 1016 := by
  have g0 := part_049_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_049_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_049_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_049_3
  exact g3
end RH1E6S02
open RH1E6S02 in
theorem solution : RS5.BandZeros ((15070861527 : ℝ) / 65536) ((15110679513 : ℝ) / 65536) 1016 := by
  apply RH1E6S02.group_049 <;> assumption
