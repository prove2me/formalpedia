-- Prove2me | solution 1 for RH1E6S12.group_010
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T08:08:28.431945+00:00
-- url     : https://prove2.me/submissions/9c1abc97-1bd8-4ea9-be99-847e31ae7ea1

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_1c.hex_a4.Thm_RH1E6S12_part_010_0
import Theorems.hex_f9.hex_65.Thm_RH1E6S12_part_010_1
import Theorems.hex_59.hex_c1.Thm_RH1E6S12_part_010_2
import Theorems.hex_bc.hex_08.Thm_RH1E6S12_part_010_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S12

theorem group_010 : RS5.BandZeros ((46235099373 : ℝ) / 65536) ((46271070122 : ℝ) / 65536) 1016 := by
  have g0 := part_010_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_010_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_010_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_010_3
  exact g3
end RH1E6S12
open RH1E6S12 in
theorem solution : RS5.BandZeros ((46235099373 : ℝ) / 65536) ((46271070122 : ℝ) / 65536) 1016 := by
  apply RH1E6S12.group_010 <;> assumption
