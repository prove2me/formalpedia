-- Prove2me | solution 1 for RH1E6S17.group_023
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T21:02:39.038134+00:00
-- url     : https://prove2.me/submissions/97212f5a-652b-4084-b808-3f235d9fb500

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_6c.hex_df.Thm_RH1E6S17_part_023_0
import Theorems.hex_a4.hex_65.Thm_RH1E6S17_part_023_1
import Theorems.hex_56.hex_dc.Thm_RH1E6S17_part_023_2
import Theorems.hex_64.hex_ad.Thm_RH1E6S17_part_023_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S17

theorem group_023 : RS5.BandZeros ((63065592305 : ℝ) / 65536) ((63100632607 : ℝ) / 65536) 1016 := by
  have g0 := part_023_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_023_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_023_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_023_3
  exact g3
end RH1E6S17
open RH1E6S17 in
theorem solution : RS5.BandZeros ((63065592305 : ℝ) / 65536) ((63100632607 : ℝ) / 65536) 1016 := by
  apply RH1E6S17.group_023 <;> assumption
