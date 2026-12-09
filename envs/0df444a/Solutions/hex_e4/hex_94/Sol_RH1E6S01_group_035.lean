-- Prove2me | solution 1 for RH1E6S01.group_035
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T00:41:02.488193+00:00
-- url     : https://prove2.me/submissions/28ce819f-7a3e-4a81-b421-8f83432ab591

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_66.hex_49.Thm_RH1E6S01_part_035_0
import Theorems.hex_f1.hex_40.Thm_RH1E6S01_part_035_1
import Theorems.hex_b3.hex_52.Thm_RH1E6S01_part_035_2
import Theorems.hex_eb.hex_db.Thm_RH1E6S01_part_035_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S01

theorem group_035 : RS5.BandZeros ((11272948526 : ℝ) / 65536) ((11313887254 : ℝ) / 65536) 1016 := by
  have g0 := part_035_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_035_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_035_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_035_3
  exact g3
end RH1E6S01
open RH1E6S01 in
theorem solution : RS5.BandZeros ((11272948526 : ℝ) / 65536) ((11313887254 : ℝ) / 65536) 1016 := by
  apply RH1E6S01.group_035 <;> assumption
