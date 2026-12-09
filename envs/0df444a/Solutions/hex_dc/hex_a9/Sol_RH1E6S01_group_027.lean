-- Prove2me | solution 1 for RH1E6S01.group_027
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T00:26:47.366735+00:00
-- url     : https://prove2.me/submissions/3bf87eb2-38b0-4d8b-a922-a23218a1533c

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_81.hex_6a.Thm_RH1E6S01_part_027_0
import Theorems.hex_e1.hex_0c.Thm_RH1E6S01_part_027_1
import Theorems.hex_47.hex_31.Thm_RH1E6S01_part_027_2
import Theorems.hex_05.hex_9d.Thm_RH1E6S01_part_027_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S01

theorem group_027 : RS5.BandZeros ((10944898735 : ℝ) / 65536) ((10985955873 : ℝ) / 65536) 1016 := by
  have g0 := part_027_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_027_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_027_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_027_3
  exact g3
end RH1E6S01
open RH1E6S01 in
theorem solution : RS5.BandZeros ((10944898735 : ℝ) / 65536) ((10985955873 : ℝ) / 65536) 1016 := by
  apply RH1E6S01.group_027 <;> assumption
