-- Prove2me | solution 1 for RH1E6S17.group_031
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T21:54:23.517494+00:00
-- url     : https://prove2.me/submissions/a5cc823a-9af1-412a-8b35-652254848d97

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_1b.hex_35.Thm_RH1E6S17_part_031_0
import Theorems.hex_60.hex_97.Thm_RH1E6S17_part_031_1
import Theorems.hex_39.hex_29.Thm_RH1E6S17_part_031_2
import Theorems.hex_e5.hex_e5.Thm_RH1E6S17_part_031_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S17

theorem group_031 : RS5.BandZeros ((63345869156 : ℝ) / 65536) ((63380879215 : ℝ) / 65536) 1016 := by
  have g0 := part_031_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_031_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_031_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_031_3
  exact g3
end RH1E6S17
open RH1E6S17 in
theorem solution : RS5.BandZeros ((63345869156 : ℝ) / 65536) ((63380879215 : ℝ) / 65536) 1016 := by
  apply RH1E6S17.group_031 <;> assumption
