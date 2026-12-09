-- Prove2me | solution 1 for RH1E6S16.group_044
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T16:52:19.048954+00:00
-- url     : https://prove2.me/submissions/3e36776f-6da6-4508-8137-e89893cb6d82

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_90.hex_f0.Thm_RH1E6S16_part_044_0
import Theorems.hex_b2.hex_57.Thm_RH1E6S16_part_044_1
import Theorems.hex_00.hex_cf.Thm_RH1E6S16_part_044_2
import Theorems.hex_5d.hex_5b.Thm_RH1E6S16_part_044_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S16

theorem group_044 : RS5.BandZeros ((60531195690 : ℝ) / 65536) ((60566362897 : ℝ) / 65536) 1016 := by
  have g0 := part_044_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_044_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_044_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_044_3
  exact g3
end RH1E6S16
open RH1E6S16 in
theorem solution : RS5.BandZeros ((60531195690 : ℝ) / 65536) ((60566362897 : ℝ) / 65536) 1016 := by
  apply RH1E6S16.group_044 <;> assumption
