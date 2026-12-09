-- Prove2me | solution 1 for RH1E6S15.group_088
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T13:44:41.642929+00:00
-- url     : https://prove2.me/submissions/20bae87f-bbc0-4915-8535-2f1c0e4c6f90

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_a7.hex_b4.Thm_RH1E6S15_part_088_0
import Theorems.hex_96.hex_20.Thm_RH1E6S15_part_088_1
import Theorems.hex_ba.hex_bc.Thm_RH1E6S15_part_088_2
import Theorems.hex_29.hex_1a.Thm_RH1E6S15_part_088_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S15

theorem group_088 : RS5.BandZeros ((58814380003 : ℝ) / 65536) ((58849615167 : ℝ) / 65536) 1016 := by
  have g0 := part_088_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_088_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_088_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_088_3
  exact g3
end RH1E6S15
open RH1E6S15 in
theorem solution : RS5.BandZeros ((58814380003 : ℝ) / 65536) ((58849615167 : ℝ) / 65536) 1016 := by
  apply RH1E6S15.group_088 <;> assumption
