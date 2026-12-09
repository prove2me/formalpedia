-- Prove2me | solution 1 for RH1E6S16.group_037
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T16:27:42.765516+00:00
-- url     : https://prove2.me/submissions/1a8ac774-308b-4282-a599-d1d260a53012

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_98.hex_04.Thm_RH1E6S16_part_037_0
import Theorems.hex_87.hex_19.Thm_RH1E6S16_part_037_1
import Theorems.hex_bc.hex_d9.Thm_RH1E6S16_part_037_2
import Theorems.hex_b4.hex_41.Thm_RH1E6S16_part_037_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S16

theorem group_037 : RS5.BandZeros ((60285010636 : ℝ) / 65536) ((60320175081 : ℝ) / 65536) 1016 := by
  have g0 := part_037_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_037_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_037_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_037_3
  exact g3
end RH1E6S16
open RH1E6S16 in
theorem solution : RS5.BandZeros ((60285010636 : ℝ) / 65536) ((60320175081 : ℝ) / 65536) 1016 := by
  apply RH1E6S16.group_037 <;> assumption
