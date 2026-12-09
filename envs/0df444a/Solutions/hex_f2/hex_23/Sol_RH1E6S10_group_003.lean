-- Prove2me | solution 1 for RH1E6S10.group_003
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T17:22:37.550082+00:00
-- url     : https://prove2.me/submissions/46ccee0b-2c5e-4562-80f1-622dc5d33df2

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_14.hex_0b.Thm_RH1E6S10_part_003_0
import Theorems.hex_7a.hex_10.Thm_RH1E6S10_part_003_1
import Theorems.hex_53.hex_f5.Thm_RH1E6S10_part_003_2
import Theorems.hex_75.hex_0e.Thm_RH1E6S10_part_003_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S10

theorem group_003 : RS5.BandZeros ((39431053397 : ℝ) / 65536) ((39467545749 : ℝ) / 65536) 1016 := by
  have g0 := part_003_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_003_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_003_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_003_3
  exact g3
end RH1E6S10
open RH1E6S10 in
theorem solution : RS5.BandZeros ((39431053397 : ℝ) / 65536) ((39467545749 : ℝ) / 65536) 1016 := by
  apply RH1E6S10.group_003 <;> assumption
