-- Prove2me | solution 1 for RH1E6S13.group_039
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T23:01:37.736413+00:00
-- url     : https://prove2.me/submissions/9032c839-9279-4367-a054-b2a8969b2149

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_32.hex_7d.Thm_RH1E6S13_part_039_0
import Theorems.hex_13.hex_3a.Thm_RH1E6S13_part_039_1
import Theorems.hex_ab.hex_d0.Thm_RH1E6S13_part_039_2
import Theorems.hex_16.hex_a8.Thm_RH1E6S13_part_039_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S13

theorem group_039 : RS5.BandZeros ((50546073338 : ℝ) / 65536) ((50581775123 : ℝ) / 65536) 1016 := by
  have g0 := part_039_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_039_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_039_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_039_3
  exact g3
end RH1E6S13
open RH1E6S13 in
theorem solution : RS5.BandZeros ((50546073338 : ℝ) / 65536) ((50581775123 : ℝ) / 65536) 1016 := by
  apply RH1E6S13.group_039 <;> assumption
