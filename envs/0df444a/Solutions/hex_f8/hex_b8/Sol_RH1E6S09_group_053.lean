-- Prove2me | solution 1 for RH1E6S09.group_053
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T10:50:27.614958+00:00
-- url     : https://prove2.me/submissions/15454663-3420-4204-b2a6-c17138dd620c

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_de.hex_77.Thm_RH1E6S09_part_053_0
import Theorems.hex_c9.hex_2d.Thm_RH1E6S09_part_053_1
import Theorems.hex_f5.hex_08.Thm_RH1E6S09_part_053_2
import Theorems.hex_e8.hex_d3.Thm_RH1E6S09_part_053_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S09

theorem group_053 : RS5.BandZeros ((37988735709 : ℝ) / 65536) ((38025321353 : ℝ) / 65536) 1016 := by
  have g0 := part_053_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_053_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_053_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_053_3
  exact g3
end RH1E6S09
open RH1E6S09 in
theorem solution : RS5.BandZeros ((37988735709 : ℝ) / 65536) ((38025321353 : ℝ) / 65536) 1016 := by
  apply RH1E6S09.group_053 <;> assumption
