-- Prove2me | solution 1 for RH1E6S00.group_021
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-19T21:37:43.848364+00:00
-- url     : https://prove2.me/submissions/27bd7b49-15b0-455c-9447-4283ae7c1fd9

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_0c.hex_5c.Thm_RH1E6S00_part_021_0
import Theorems.hex_ad.hex_79.Thm_RH1E6S00_part_021_1
import Theorems.hex_ae.hex_74.Thm_RH1E6S00_part_021_2
import Theorems.hex_d5.hex_34.Thm_RH1E6S00_part_021_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S00

theorem group_021 : RS5.BandZeros ((7455560478 : ℝ) / 65536) ((7498210293 : ℝ) / 65536) 1016 := by
  have g0 := part_021_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_021_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_021_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_021_3
  exact g3
end RH1E6S00
open RH1E6S00 in
theorem solution : RS5.BandZeros ((7455560478 : ℝ) / 65536) ((7498210293 : ℝ) / 65536) 1016 := by
  apply RH1E6S00.group_021 <;> assumption
