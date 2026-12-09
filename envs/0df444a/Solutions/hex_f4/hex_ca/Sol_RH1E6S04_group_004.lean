-- Prove2me | solution 1 for RH1E6S04.group_004
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T08:40:50.091154+00:00
-- url     : https://prove2.me/submissions/d04c5958-adbc-40f2-9319-6b6fb9e19387

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_5a.hex_d0.Thm_RH1E6S04_part_004_0
import Theorems.hex_7d.hex_4d.Thm_RH1E6S04_part_004_1
import Theorems.hex_b3.hex_78.Thm_RH1E6S04_part_004_2
import Theorems.hex_9c.hex_85.Thm_RH1E6S04_part_004_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S04

theorem group_004 : RS5.BandZeros ((19816079111 : ℝ) / 65536) ((19854888843 : ℝ) / 65536) 1016 := by
  have g0 := part_004_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_004_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_004_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_004_3
  exact g3
end RH1E6S04
open RH1E6S04 in
theorem solution : RS5.BandZeros ((19816079111 : ℝ) / 65536) ((19854888843 : ℝ) / 65536) 1016 := by
  apply RH1E6S04.group_004 <;> assumption
