-- Prove2me | solution 1 for RH1E6S12.group_051
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T10:05:25.012572+00:00
-- url     : https://prove2.me/submissions/f9a68941-0fe3-48ee-a3a0-fbb3bb028e07

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_51.hex_a0.Thm_RH1E6S12_part_051_0
import Theorems.hex_f2.hex_9a.Thm_RH1E6S12_part_051_1
import Theorems.hex_45.hex_a3.Thm_RH1E6S12_part_051_2
import Theorems.hex_64.hex_5b.Thm_RH1E6S12_part_051_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S12

theorem group_051 : RS5.BandZeros ((47708136872 : ℝ) / 65536) ((47744028936 : ℝ) / 65536) 1016 := by
  have g0 := part_051_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_051_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_051_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_051_3
  exact g3
end RH1E6S12
open RH1E6S12 in
theorem solution : RS5.BandZeros ((47708136872 : ℝ) / 65536) ((47744028936 : ℝ) / 65536) 1016 := by
  apply RH1E6S12.group_051 <;> assumption
