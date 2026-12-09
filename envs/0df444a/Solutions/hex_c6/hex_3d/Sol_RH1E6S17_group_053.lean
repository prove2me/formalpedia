-- Prove2me | solution 1 for RH1E6S17.group_053
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T22:51:22.10498+00:00
-- url     : https://prove2.me/submissions/fef0fddb-e2b5-4522-bc75-0692c9dd80c5

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_da.hex_8d.Thm_RH1E6S17_part_053_0
import Theorems.hex_29.hex_f0.Thm_RH1E6S17_part_053_1
import Theorems.hex_f7.hex_a2.Thm_RH1E6S17_part_053_2
import Theorems.hex_e2.hex_fd.Thm_RH1E6S17_part_053_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S17

theorem group_053 : RS5.BandZeros ((64116097036 : ℝ) / 65536) ((64151071716 : ℝ) / 65536) 1016 := by
  have g0 := part_053_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_053_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_053_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_053_3
  exact g3
end RH1E6S17
open RH1E6S17 in
theorem solution : RS5.BandZeros ((64116097036 : ℝ) / 65536) ((64151071716 : ℝ) / 65536) 1016 := by
  apply RH1E6S17.group_053 <;> assumption
