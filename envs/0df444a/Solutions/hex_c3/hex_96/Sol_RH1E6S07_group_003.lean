-- Prove2me | solution 1 for RH1E6S07.group_003
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T23:13:00.088427+00:00
-- url     : https://prove2.me/submissions/98a04cad-1191-4639-b6ce-51948984633d

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_65.hex_dc.Thm_RH1E6S07_part_003_0
import Theorems.hex_29.hex_4c.Thm_RH1E6S07_part_003_1
import Theorems.hex_96.hex_f8.Thm_RH1E6S07_part_003_2
import Theorems.hex_b3.hex_05.Thm_RH1E6S07_part_003_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S07

theorem group_003 : RS5.BandZeros ((29603449354 : ℝ) / 65536) ((29640849146 : ℝ) / 65536) 1016 := by
  have g0 := part_003_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_003_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_003_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_003_3
  exact g3
end RH1E6S07
open RH1E6S07 in
theorem solution : RS5.BandZeros ((29603449354 : ℝ) / 65536) ((29640849146 : ℝ) / 65536) 1016 := by
  apply RH1E6S07.group_003 <;> assumption
