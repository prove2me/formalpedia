-- Prove2me | solution 1 for RH1E6S11.group_074
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T06:44:11.536846+00:00
-- url     : https://prove2.me/submissions/9f61cbc9-ce3b-477d-9961-0d6252ee48bb

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_69.hex_39.Thm_RH1E6S11_part_074_0
import Theorems.hex_06.hex_38.Thm_RH1E6S11_part_074_1
import Theorems.hex_7d.hex_db.Thm_RH1E6S11_part_074_2
import Theorems.hex_60.hex_07.Thm_RH1E6S11_part_074_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S11

theorem group_074 : RS5.BandZeros ((45272429385 : ℝ) / 65536) ((45308461053 : ℝ) / 65536) 1016 := by
  have g0 := part_074_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_074_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_074_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_074_3
  exact g3
end RH1E6S11
open RH1E6S11 in
theorem solution : RS5.BandZeros ((45272429385 : ℝ) / 65536) ((45308461053 : ℝ) / 65536) 1016 := by
  apply RH1E6S11.group_074 <;> assumption
