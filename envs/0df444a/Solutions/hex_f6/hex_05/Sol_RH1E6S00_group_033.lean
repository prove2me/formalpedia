-- Prove2me | solution 1 for RH1E6S00.group_033
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-19T22:01:02.713073+00:00
-- url     : https://prove2.me/submissions/2ae0f214-cc53-4763-9fdc-f18cd40f8160

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_2b.hex_9f.Thm_RH1E6S00_part_033_0
import Theorems.hex_c1.hex_cd.Thm_RH1E6S00_part_033_1
import Theorems.hex_25.hex_a5.Thm_RH1E6S00_part_033_2
import Theorems.hex_f9.hex_f7.Thm_RH1E6S00_part_033_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S00

theorem group_033 : RS5.BandZeros ((7965880653 : ℝ) / 65536) ((8008250536 : ℝ) / 65536) 1016 := by
  have g0 := part_033_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_033_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_033_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_033_3
  exact g3
end RH1E6S00
open RH1E6S00 in
theorem solution : RS5.BandZeros ((7965880653 : ℝ) / 65536) ((8008250536 : ℝ) / 65536) 1016 := by
  apply RH1E6S00.group_033 <;> assumption
