-- Prove2me | solution 1 for RH1E6S13.group_049
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T23:46:22.483802+00:00
-- url     : https://prove2.me/submissions/40a0d1f8-6c28-4d83-b300-14066a3057ac

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_55.hex_00.Thm_RH1E6S13_part_049_0
import Theorems.hex_54.hex_1e.Thm_RH1E6S13_part_049_1
import Theorems.hex_3c.hex_df.Thm_RH1E6S13_part_049_2
import Theorems.hex_da.hex_6c.Thm_RH1E6S13_part_049_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S13

theorem group_049 : RS5.BandZeros ((50902994651 : ℝ) / 65536) ((50938666240 : ℝ) / 65536) 1016 := by
  have g0 := part_049_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_049_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_049_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_049_3
  exact g3
end RH1E6S13
open RH1E6S13 in
theorem solution : RS5.BandZeros ((50902994651 : ℝ) / 65536) ((50938666240 : ℝ) / 65536) 1016 := by
  apply RH1E6S13.group_049 <;> assumption
