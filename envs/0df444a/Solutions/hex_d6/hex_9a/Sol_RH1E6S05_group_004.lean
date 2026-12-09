-- Prove2me | solution 1 for RH1E6S05.group_004
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T12:25:45.613784+00:00
-- url     : https://prove2.me/submissions/c351bf9d-425b-4d22-98a3-0b892927dda8

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_37.hex_7f.Thm_RH1E6S05_part_004_0
import Theorems.hex_de.hex_2b.Thm_RH1E6S05_part_004_1
import Theorems.hex_84.hex_f8.Thm_RH1E6S05_part_004_2
import Theorems.hex_79.hex_4b.Thm_RH1E6S05_part_004_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S05

theorem group_004 : RS5.BandZeros ((23090682371 : ℝ) / 65536) ((23128949863 : ℝ) / 65536) 1016 := by
  have g0 := part_004_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_004_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_004_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_004_3
  exact g3
end RH1E6S05
open RH1E6S05 in
theorem solution : RS5.BandZeros ((23090682371 : ℝ) / 65536) ((23128949863 : ℝ) / 65536) 1016 := by
  apply RH1E6S05.group_004 <;> assumption
