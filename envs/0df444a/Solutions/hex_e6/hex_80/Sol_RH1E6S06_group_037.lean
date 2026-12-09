-- Prove2me | solution 1 for RH1E6S06.group_037
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T18:58:03.053194+00:00
-- url     : https://prove2.me/submissions/19b381bd-56ad-4e91-a8ef-854bedd84f6d

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_17.hex_fd.Thm_RH1E6S06_part_037_0
import Theorems.hex_48.hex_10.Thm_RH1E6S06_part_037_1
import Theorems.hex_ec.hex_a3.Thm_RH1E6S06_part_037_2
import Theorems.hex_b4.hex_66.Thm_RH1E6S06_part_037_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S06

theorem group_037 : RS5.BandZeros ((27610520520 : ℝ) / 65536) ((27648162460 : ℝ) / 65536) 1016 := by
  have g0 := part_037_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_037_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_037_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_037_3
  exact g3
end RH1E6S06
open RH1E6S06 in
theorem solution : RS5.BandZeros ((27610520520 : ℝ) / 65536) ((27648162460 : ℝ) / 65536) 1016 := by
  apply RH1E6S06.group_037 <;> assumption
