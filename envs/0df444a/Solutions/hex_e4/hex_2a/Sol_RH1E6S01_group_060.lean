-- Prove2me | solution 1 for RH1E6S01.group_060
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T01:32:17.235841+00:00
-- url     : https://prove2.me/submissions/25ab35ac-e7d0-45d4-986b-55f404f0a4ba

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_23.hex_89.Thm_RH1E6S01_part_060_0
import Theorems.hex_06.hex_da.Thm_RH1E6S01_part_060_1
import Theorems.hex_f2.hex_1c.Thm_RH1E6S01_part_060_2
import Theorems.hex_dc.hex_a7.Thm_RH1E6S01_part_060_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S01

theorem group_060 : RS5.BandZeros ((12292208562 : ℝ) / 65536) ((12332814074 : ℝ) / 65536) 1016 := by
  have g0 := part_060_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_060_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_060_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_060_3
  exact g3
end RH1E6S01
open RH1E6S01 in
theorem solution : RS5.BandZeros ((12292208562 : ℝ) / 65536) ((12332814074 : ℝ) / 65536) 1016 := by
  apply RH1E6S01.group_060 <;> assumption
