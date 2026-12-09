-- Prove2me | solution 1 for RH1E6S17.group_089
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T00:43:54.789251+00:00
-- url     : https://prove2.me/submissions/5c46afcf-1792-450e-8070-eb854982ddd3

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_3e.hex_dc.Thm_RH1E6S17_part_089_0
import Theorems.hex_4c.hex_c1.Thm_RH1E6S17_part_089_1
import Theorems.hex_7e.hex_f8.Thm_RH1E6S17_part_089_2
import Theorems.hex_bc.hex_c9.Thm_RH1E6S17_part_089_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S17

theorem group_089 : RS5.BandZeros ((65374798852 : ℝ) / 65536) ((65409742557 : ℝ) / 65536) 1016 := by
  have g0 := part_089_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_089_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_089_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_089_3
  exact g3
end RH1E6S17
open RH1E6S17 in
theorem solution : RS5.BandZeros ((65374798852 : ℝ) / 65536) ((65409742557 : ℝ) / 65536) 1016 := by
  apply RH1E6S17.group_089 <;> assumption
