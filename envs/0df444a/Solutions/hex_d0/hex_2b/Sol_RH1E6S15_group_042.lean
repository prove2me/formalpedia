-- Prove2me | solution 1 for RH1E6S15.group_042
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T10:38:23.787815+00:00
-- url     : https://prove2.me/submissions/aff75582-efe7-4484-9e20-49fdce9f5f38

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_a6.hex_3b.Thm_RH1E6S15_part_042_0
import Theorems.hex_ce.hex_33.Thm_RH1E6S15_part_042_1
import Theorems.hex_67.hex_7e.Thm_RH1E6S15_part_042_2
import Theorems.hex_3b.hex_ce.Thm_RH1E6S15_part_042_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S15

theorem group_042 : RS5.BandZeros ((57191080144 : ℝ) / 65536) ((57226414259 : ℝ) / 65536) 1016 := by
  have g0 := part_042_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_042_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_042_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_042_3
  exact g3
end RH1E6S15
open RH1E6S15 in
theorem solution : RS5.BandZeros ((57191080144 : ℝ) / 65536) ((57226414259 : ℝ) / 65536) 1016 := by
  apply RH1E6S15.group_042 <;> assumption
