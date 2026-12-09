-- Prove2me | solution 1 for RH1E6S05.group_076
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T16:25:40.064292+00:00
-- url     : https://prove2.me/submissions/3dbc0352-f2cb-405c-be69-43b13cfa6055

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_ad.hex_cb.Thm_RH1E6S05_part_076_0
import Theorems.hex_c4.hex_79.Thm_RH1E6S05_part_076_1
import Theorems.hex_ec.hex_52.Thm_RH1E6S05_part_076_2
import Theorems.hex_27.hex_5d.Thm_RH1E6S05_part_076_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S05

theorem group_076 : RS5.BandZeros ((25831174450 : ℝ) / 65536) ((25869035145 : ℝ) / 65536) 1016 := by
  have g0 := part_076_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_076_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_076_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_076_3
  exact g3
end RH1E6S05
open RH1E6S05 in
theorem solution : RS5.BandZeros ((25831174450 : ℝ) / 65536) ((25869035145 : ℝ) / 65536) 1016 := by
  apply RH1E6S05.group_076 <;> assumption
