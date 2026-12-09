-- Prove2me | solution 1 for RH1E6S17.group_066
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T23:30:15.513079+00:00
-- url     : https://prove2.me/submissions/bb4e749a-37bd-4062-86b9-5870011c10ee

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_c9.hex_ef.Thm_RH1E6S17_part_066_0
import Theorems.hex_6c.hex_31.Thm_RH1E6S17_part_066_1
import Theorems.hex_7e.hex_88.Thm_RH1E6S17_part_066_2
import Theorems.hex_09.hex_79.Thm_RH1E6S17_part_066_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S17

theorem group_066 : RS5.BandZeros ((64570867532 : ℝ) / 65536) ((64605830159 : ℝ) / 65536) 1016 := by
  have g0 := part_066_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_066_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_066_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_066_3
  exact g3
end RH1E6S17
open RH1E6S17 in
theorem solution : RS5.BandZeros ((64570867532 : ℝ) / 65536) ((64605830159 : ℝ) / 65536) 1016 := by
  apply RH1E6S17.group_066 <;> assumption
