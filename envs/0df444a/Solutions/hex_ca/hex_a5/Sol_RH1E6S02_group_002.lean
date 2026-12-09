-- Prove2me | solution 1 for RH1E6S02.group_002
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T02:20:06.697065+00:00
-- url     : https://prove2.me/submissions/e4d99e8b-ddf0-46d3-829b-e65659577cc3

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_da.hex_ba.Thm_RH1E6S02_part_002_0
import Theorems.hex_31.hex_43.Thm_RH1E6S02_part_002_1
import Theorems.hex_0a.hex_6a.Thm_RH1E6S02_part_002_2
import Theorems.hex_0f.hex_c4.Thm_RH1E6S02_part_002_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S02

theorem group_002 : RS5.BandZeros ((13187905965 : ℝ) / 65536) ((13228207523 : ℝ) / 65536) 1016 := by
  have g0 := part_002_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_002_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_002_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_002_3
  exact g3
end RH1E6S02
open RH1E6S02 in
theorem solution : RS5.BandZeros ((13187905965 : ℝ) / 65536) ((13228207523 : ℝ) / 65536) 1016 := by
  apply RH1E6S02.group_002 <;> assumption
