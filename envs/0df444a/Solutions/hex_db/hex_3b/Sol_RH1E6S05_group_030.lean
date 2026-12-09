-- Prove2me | solution 1 for RH1E6S05.group_030
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T13:45:55.364778+00:00
-- url     : https://prove2.me/submissions/86489138-7463-40b9-b4e8-03ae6b94a4a1

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_94.hex_b2.Thm_RH1E6S05_part_030_0
import Theorems.hex_fa.hex_3b.Thm_RH1E6S05_part_030_1
import Theorems.hex_8d.hex_ed.Thm_RH1E6S05_part_030_2
import Theorems.hex_aa.hex_6f.Thm_RH1E6S05_part_030_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S05

theorem group_030 : RS5.BandZeros ((24083552374 : ℝ) / 65536) ((24121673234 : ℝ) / 65536) 1016 := by
  have g0 := part_030_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_030_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_030_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_030_3
  exact g3
end RH1E6S05
open RH1E6S05 in
theorem solution : RS5.BandZeros ((24083552374 : ℝ) / 65536) ((24121673234 : ℝ) / 65536) 1016 := by
  apply RH1E6S05.group_030 <;> assumption
