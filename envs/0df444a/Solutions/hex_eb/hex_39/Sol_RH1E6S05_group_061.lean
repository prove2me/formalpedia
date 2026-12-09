-- Prove2me | solution 1 for RH1E6S05.group_061
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T15:54:57.923385+00:00
-- url     : https://prove2.me/submissions/cfddfc88-3c39-4e2e-bc27-09859b532486

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_6b.hex_c4.Thm_RH1E6S05_part_061_0
import Theorems.hex_3d.hex_2b.Thm_RH1E6S05_part_061_1
import Theorems.hex_3c.hex_88.Thm_RH1E6S05_part_061_2
import Theorems.hex_02.hex_ee.Thm_RH1E6S05_part_061_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S05

theorem group_061 : RS5.BandZeros ((25262506415 : ℝ) / 65536) ((25300443492 : ℝ) / 65536) 1016 := by
  have g0 := part_061_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_061_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_061_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_061_3
  exact g3
end RH1E6S05
open RH1E6S05 in
theorem solution : RS5.BandZeros ((25262506415 : ℝ) / 65536) ((25300443492 : ℝ) / 65536) 1016 := by
  apply RH1E6S05.group_061 <;> assumption
