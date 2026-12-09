-- Prove2me | solution 1 for RH1E6S04.group_007
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T08:48:13.611445+00:00
-- url     : https://prove2.me/submissions/94a09710-e026-45a3-b416-fea49e1499b1

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_d4.hex_48.Thm_RH1E6S04_part_007_0
import Theorems.hex_61.hex_94.Thm_RH1E6S04_part_007_1
import Theorems.hex_39.hex_3a.Thm_RH1E6S04_part_007_2
import Theorems.hex_4d.hex_eb.Thm_RH1E6S04_part_007_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S04

theorem group_007 : RS5.BandZeros ((19932449052 : ℝ) / 65536) ((19971237742 : ℝ) / 65536) 1016 := by
  have g0 := part_007_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_007_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_007_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_007_3
  exact g3
end RH1E6S04
open RH1E6S04 in
theorem solution : RS5.BandZeros ((19932449052 : ℝ) / 65536) ((19971237742 : ℝ) / 65536) 1016 := by
  apply RH1E6S04.group_007 <;> assumption
