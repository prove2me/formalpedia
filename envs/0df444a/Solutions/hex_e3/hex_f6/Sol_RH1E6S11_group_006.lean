-- Prove2me | solution 1 for RH1E6S11.group_006
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T03:29:08.044723+00:00
-- url     : https://prove2.me/submissions/1d4648be-5f0a-4cb2-aabf-24447577ae53

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_04.hex_ab.Thm_RH1E6S11_part_006_0
import Theorems.hex_0c.hex_90.Thm_RH1E6S11_part_006_1
import Theorems.hex_d4.hex_d1.Thm_RH1E6S11_part_006_2
import Theorems.hex_51.hex_97.Thm_RH1E6S11_part_006_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S11

theorem group_006 : RS5.BandZeros ((42815739786 : ℝ) / 65536) ((42851954304 : ℝ) / 65536) 1016 := by
  have g0 := part_006_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_006_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_006_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_006_3
  exact g3
end RH1E6S11
open RH1E6S11 in
theorem solution : RS5.BandZeros ((42815739786 : ℝ) / 65536) ((42851954304 : ℝ) / 65536) 1016 := by
  apply RH1E6S11.group_006 <;> assumption
