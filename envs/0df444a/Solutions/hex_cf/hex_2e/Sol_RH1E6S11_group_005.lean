-- Prove2me | solution 1 for RH1E6S11.group_005
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T03:26:19.066665+00:00
-- url     : https://prove2.me/submissions/feea4c44-e30e-42b9-8e12-c23d812ff93a

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_08.hex_c2.Thm_RH1E6S11_part_005_0
import Theorems.hex_2b.hex_13.Thm_RH1E6S11_part_005_1
import Theorems.hex_de.hex_bd.Thm_RH1E6S11_part_005_2
import Theorems.hex_c1.hex_91.Thm_RH1E6S11_part_005_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S11

theorem group_005 : RS5.BandZeros ((42779522617 : ℝ) / 65536) ((42815739786 : ℝ) / 65536) 1016 := by
  have g0 := part_005_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_005_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_005_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_005_3
  exact g3
end RH1E6S11
open RH1E6S11 in
theorem solution : RS5.BandZeros ((42779522617 : ℝ) / 65536) ((42815739786 : ℝ) / 65536) 1016 := by
  apply RH1E6S11.group_005 <;> assumption
