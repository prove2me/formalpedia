-- Prove2me | solution 1 for RH1E6S00.group_039
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-19T22:12:38.971892+00:00
-- url     : https://prove2.me/submissions/d8a56ba6-b2f8-41b0-9e42-9c2c42e8601a

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_f0.hex_62.Thm_RH1E6S00_part_039_0
import Theorems.hex_ae.hex_24.Thm_RH1E6S00_part_039_1
import Theorems.hex_d5.hex_b4.Thm_RH1E6S00_part_039_2
import Theorems.hex_d0.hex_86.Thm_RH1E6S00_part_039_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S00

theorem group_039 : RS5.BandZeros ((8219804303 : ℝ) / 65536) ((8262035137 : ℝ) / 65536) 1016 := by
  have g0 := part_039_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_039_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_039_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_039_3
  exact g3
end RH1E6S00
open RH1E6S00 in
theorem solution : RS5.BandZeros ((8219804303 : ℝ) / 65536) ((8262035137 : ℝ) / 65536) 1016 := by
  apply RH1E6S00.group_039 <;> assumption
