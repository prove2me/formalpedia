-- Prove2me | solution 1 for RH1E6S04.group_044
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T10:12:46.818954+00:00
-- url     : https://prove2.me/submissions/824e63bc-2889-4f7b-9b3c-320107bd47f6

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_32.hex_e8.Thm_RH1E6S04_part_044_0
import Theorems.hex_40.hex_c2.Thm_RH1E6S04_part_044_1
import Theorems.hex_73.hex_25.Thm_RH1E6S04_part_044_2
import Theorems.hex_f2.hex_1c.Thm_RH1E6S04_part_044_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S04

theorem group_044 : RS5.BandZeros ((21362778489 : ℝ) / 65536) ((21401300894 : ℝ) / 65536) 1016 := by
  have g0 := part_044_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_044_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_044_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_044_3
  exact g3
end RH1E6S04
open RH1E6S04 in
theorem solution : RS5.BandZeros ((21362778489 : ℝ) / 65536) ((21401300894 : ℝ) / 65536) 1016 := by
  apply RH1E6S04.group_044 <;> assumption
