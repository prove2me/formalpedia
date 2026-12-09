-- Prove2me | solution 1 for RH1E6S02.group_071
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T04:47:27.672414+00:00
-- url     : https://prove2.me/submissions/406dead4-690c-494e-ae7b-f9e487158bd5

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_d5.hex_85.Thm_RH1E6S02_part_071_0
import Theorems.hex_5e.hex_99.Thm_RH1E6S02_part_071_1
import Theorems.hex_95.hex_91.Thm_RH1E6S02_part_071_2
import Theorems.hex_18.hex_1d.Thm_RH1E6S02_part_071_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S02

theorem group_071 : RS5.BandZeros ((15944417552 : ℝ) / 65536) ((15984034581 : ℝ) / 65536) 1016 := by
  have g0 := part_071_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_071_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_071_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_071_3
  exact g3
end RH1E6S02
open RH1E6S02 in
theorem solution : RS5.BandZeros ((15944417552 : ℝ) / 65536) ((15984034581 : ℝ) / 65536) 1016 := by
  apply RH1E6S02.group_071 <;> assumption
