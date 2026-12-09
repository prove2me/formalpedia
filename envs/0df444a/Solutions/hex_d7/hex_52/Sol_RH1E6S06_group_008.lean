-- Prove2me | solution 1 for RH1E6S06.group_008
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T17:43:28.55369+00:00
-- url     : https://prove2.me/submissions/563314f9-1fc5-4bfc-86ef-c0ac5f79fb79

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_35.hex_29.Thm_RH1E6S06_part_008_0
import Theorems.hex_e2.hex_99.Thm_RH1E6S06_part_008_1
import Theorems.hex_03.hex_8c.Thm_RH1E6S06_part_008_2
import Theorems.hex_c3.hex_37.Thm_RH1E6S06_part_008_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S06

theorem group_008 : RS5.BandZeros ((26516822473 : ℝ) / 65536) ((26554591682 : ℝ) / 65536) 1016 := by
  have g0 := part_008_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_008_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_008_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_008_3
  exact g3
end RH1E6S06
open RH1E6S06 in
theorem solution : RS5.BandZeros ((26516822473 : ℝ) / 65536) ((26554591682 : ℝ) / 65536) 1016 := by
  apply RH1E6S06.group_008 <;> assumption
