-- Prove2me | solution 1 for RH1E6S01.group_038
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T00:48:03.66262+00:00
-- url     : https://prove2.me/submissions/de6e1277-8ebc-468b-a25c-48e16358a196

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_5b.hex_3b.Thm_RH1E6S01_part_038_0
import Theorems.hex_8f.hex_3a.Thm_RH1E6S01_part_038_1
import Theorems.hex_83.hex_99.Thm_RH1E6S01_part_038_2
import Theorems.hex_d4.hex_ff.Thm_RH1E6S01_part_038_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S01

theorem group_038 : RS5.BandZeros ((11395711248 : ℝ) / 65536) ((11436606716 : ℝ) / 65536) 1016 := by
  have g0 := part_038_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_038_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_038_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_038_3
  exact g3
end RH1E6S01
open RH1E6S01 in
theorem solution : RS5.BandZeros ((11395711248 : ℝ) / 65536) ((11436606716 : ℝ) / 65536) 1016 := by
  apply RH1E6S01.group_038 <;> assumption
