-- Prove2me | solution 1 for RH1E6S07.group_004
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T23:13:02.28631+00:00
-- url     : https://prove2.me/submissions/57de16b9-f197-432f-85e5-6c7ca3c658a5

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_8f.hex_e4.Thm_RH1E6S07_part_004_0
import Theorems.hex_bd.hex_01.Thm_RH1E6S07_part_004_1
import Theorems.hex_84.hex_b6.Thm_RH1E6S07_part_004_2
import Theorems.hex_26.hex_d4.Thm_RH1E6S07_part_004_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S07

theorem group_004 : RS5.BandZeros ((29640849146 : ℝ) / 65536) ((29678255590 : ℝ) / 65536) 1016 := by
  have g0 := part_004_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_004_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_004_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_004_3
  exact g3
end RH1E6S07
open RH1E6S07 in
theorem solution : RS5.BandZeros ((29640849146 : ℝ) / 65536) ((29678255590 : ℝ) / 65536) 1016 := by
  apply RH1E6S07.group_004 <;> assumption
