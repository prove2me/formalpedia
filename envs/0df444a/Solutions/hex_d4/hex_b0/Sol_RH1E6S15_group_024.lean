-- Prove2me | solution 1 for RH1E6S15.group_024
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T09:32:48.772829+00:00
-- url     : https://prove2.me/submissions/50ba3aa3-2f4e-4edb-9edc-f83706859fe8

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_cb.hex_a6.Thm_RH1E6S15_part_024_0
import Theorems.hex_d1.hex_06.Thm_RH1E6S15_part_024_1
import Theorems.hex_1d.hex_7e.Thm_RH1E6S15_part_024_2
import Theorems.hex_69.hex_a6.Thm_RH1E6S15_part_024_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S15

theorem group_024 : RS5.BandZeros ((56554828356 : ℝ) / 65536) ((56590216246 : ℝ) / 65536) 1016 := by
  have g0 := part_024_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_024_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_024_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_024_3
  exact g3
end RH1E6S15
open RH1E6S15 in
theorem solution : RS5.BandZeros ((56554828356 : ℝ) / 65536) ((56590216246 : ℝ) / 65536) 1016 := by
  apply RH1E6S15.group_024 <;> assumption
