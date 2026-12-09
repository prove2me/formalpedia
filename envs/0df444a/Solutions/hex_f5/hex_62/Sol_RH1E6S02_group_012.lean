-- Prove2me | solution 1 for RH1E6S02.group_012
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T02:41:39.045465+00:00
-- url     : https://prove2.me/submissions/6b7d5ed5-f531-4187-8df5-1c3a52092dac

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_16.hex_9e.Thm_RH1E6S02_part_012_0
import Theorems.hex_a2.hex_58.Thm_RH1E6S02_part_012_1
import Theorems.hex_5b.hex_8c.Thm_RH1E6S02_part_012_2
import Theorems.hex_61.hex_9a.Thm_RH1E6S02_part_012_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S02

theorem group_012 : RS5.BandZeros ((13590570809 : ℝ) / 65536) ((13630768834 : ℝ) / 65536) 1016 := by
  have g0 := part_012_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_012_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_012_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_012_3
  exact g3
end RH1E6S02
open RH1E6S02 in
theorem solution : RS5.BandZeros ((13590570809 : ℝ) / 65536) ((13630768834 : ℝ) / 65536) 1016 := by
  apply RH1E6S02.group_012 <;> assumption
