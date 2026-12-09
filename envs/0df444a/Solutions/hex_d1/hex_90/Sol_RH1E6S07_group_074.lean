-- Prove2me | solution 1 for RH1E6S07.group_074
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T02:33:36.988688+00:00
-- url     : https://prove2.me/submissions/7260e987-0b17-4c04-9225-720b6c89ec91

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_71.hex_64.Thm_RH1E6S07_part_074_0
import Theorems.hex_9e.hex_5a.Thm_RH1E6S07_part_074_1
import Theorems.hex_0a.hex_94.Thm_RH1E6S07_part_074_2
import Theorems.hex_70.hex_91.Thm_RH1E6S07_part_074_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S07

theorem group_074 : RS5.BandZeros ((32249343224 : ℝ) / 65536) ((32286485195 : ℝ) / 65536) 1016 := by
  have g0 := part_074_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_074_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_074_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_074_3
  exact g3
end RH1E6S07
open RH1E6S07 in
theorem solution : RS5.BandZeros ((32249343224 : ℝ) / 65536) ((32286485195 : ℝ) / 65536) 1016 := by
  apply RH1E6S07.group_074 <;> assumption
