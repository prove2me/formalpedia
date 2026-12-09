-- Prove2me | solution 1 for RH1E6S02.group_019
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T02:55:59.714185+00:00
-- url     : https://prove2.me/submissions/176c5d10-908a-4210-a725-2b916a3d4619

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_8a.hex_0e.Thm_RH1E6S02_part_019_0
import Theorems.hex_30.hex_96.Thm_RH1E6S02_part_019_1
import Theorems.hex_8b.hex_62.Thm_RH1E6S02_part_019_2
import Theorems.hex_be.hex_3b.Thm_RH1E6S02_part_019_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S02

theorem group_019 : RS5.BandZeros ((13871756149 : ℝ) / 65536) ((13911892971 : ℝ) / 65536) 1016 := by
  have g0 := part_019_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_019_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_019_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_019_3
  exact g3
end RH1E6S02
open RH1E6S02 in
theorem solution : RS5.BandZeros ((13871756149 : ℝ) / 65536) ((13911892971 : ℝ) / 65536) 1016 := by
  apply RH1E6S02.group_019 <;> assumption
