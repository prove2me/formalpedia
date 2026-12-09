-- Prove2me | solution 1 for RH1E6S01.group_070
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T01:53:46.173192+00:00
-- url     : https://prove2.me/submissions/d00b4be9-4739-4a20-9692-eed23003155c

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_6d.hex_69.Thm_RH1E6S01_part_070_0
import Theorems.hex_47.hex_8c.Thm_RH1E6S01_part_070_1
import Theorems.hex_19.hex_b9.Thm_RH1E6S01_part_070_2
import Theorems.hex_a7.hex_50.Thm_RH1E6S01_part_070_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S01

theorem group_070 : RS5.BandZeros ((12697607013 : ℝ) / 65536) ((12738075348 : ℝ) / 65536) 1016 := by
  have g0 := part_070_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_070_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_070_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_070_3
  exact g3
end RH1E6S01
open RH1E6S01 in
theorem solution : RS5.BandZeros ((12697607013 : ℝ) / 65536) ((12738075348 : ℝ) / 65536) 1016 := by
  apply RH1E6S01.group_070 <;> assumption
