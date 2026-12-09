-- Prove2me | solution 1 for RH1E6S06.group_086
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T22:57:32.880083+00:00
-- url     : https://prove2.me/submissions/37c3e29f-b844-4434-9855-e8950653e994

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_6c.hex_a3.Thm_RH1E6S06_part_086_0
import Theorems.hex_22.hex_2b.Thm_RH1E6S06_part_086_1
import Theorems.hex_10.hex_bd.Thm_RH1E6S06_part_086_2
import Theorems.hex_bb.hex_ed.Thm_RH1E6S06_part_086_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S06

theorem group_086 : RS5.BandZeros ((29449747924 : ℝ) / 65536) ((29487183571 : ℝ) / 65536) 1016 := by
  have g0 := part_086_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_086_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_086_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_086_3
  exact g3
end RH1E6S06
open RH1E6S06 in
theorem solution : RS5.BandZeros ((29449747924 : ℝ) / 65536) ((29487183571 : ℝ) / 65536) 1016 := by
  apply RH1E6S06.group_086 <;> assumption
