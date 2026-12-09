-- Prove2me | solution 1 for RH1E6S14.group_076
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T07:01:31.638851+00:00
-- url     : https://prove2.me/submissions/7552331c-7a06-4206-8d18-9185ee723e79

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_4f.hex_68.Thm_RH1E6S14_part_076_0
import Theorems.hex_18.hex_14.Thm_RH1E6S14_part_076_1
import Theorems.hex_fd.hex_aa.Thm_RH1E6S14_part_076_2
import Theorems.hex_90.hex_7e.Thm_RH1E6S14_part_076_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S14

theorem group_076 : RS5.BandZeros ((55127954587 : ℝ) / 65536) ((55163403324 : ℝ) / 65536) 1016 := by
  have g0 := part_076_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_076_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_076_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_076_3
  exact g3
end RH1E6S14
open RH1E6S14 in
theorem solution : RS5.BandZeros ((55127954587 : ℝ) / 65536) ((55163403324 : ℝ) / 65536) 1016 := by
  apply RH1E6S14.group_076 <;> assumption
