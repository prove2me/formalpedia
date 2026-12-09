-- Prove2me | solution 1 for RH1E6S04.group_021
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T09:20:27.785219+00:00
-- url     : https://prove2.me/submissions/57af13ed-fd1f-4fb5-82df-3a069bf6235b

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_73.hex_3a.Thm_RH1E6S04_part_021_0
import Theorems.hex_8d.hex_d4.Thm_RH1E6S04_part_021_1
import Theorems.hex_10.hex_fc.Thm_RH1E6S04_part_021_2
import Theorems.hex_d6.hex_0c.Thm_RH1E6S04_part_021_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S04

theorem group_021 : RS5.BandZeros ((20474737888 : ℝ) / 65536) ((20513420890 : ℝ) / 65536) 1016 := by
  have g0 := part_021_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_021_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_021_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_021_3
  exact g3
end RH1E6S04
open RH1E6S04 in
theorem solution : RS5.BandZeros ((20474737888 : ℝ) / 65536) ((20513420890 : ℝ) / 65536) 1016 := by
  apply RH1E6S04.group_021 <;> assumption
