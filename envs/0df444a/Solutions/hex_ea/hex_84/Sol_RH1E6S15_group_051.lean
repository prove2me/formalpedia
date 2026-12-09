-- Prove2me | solution 1 for RH1E6S15.group_051
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T11:10:11.935485+00:00
-- url     : https://prove2.me/submissions/31d43ba1-1e5a-4379-adcd-2804901acf3c

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_3a.hex_99.Thm_RH1E6S15_part_051_0
import Theorems.hex_68.hex_f5.Thm_RH1E6S15_part_051_1
import Theorems.hex_28.hex_f9.Thm_RH1E6S15_part_051_2
import Theorems.hex_fd.hex_a8.Thm_RH1E6S15_part_051_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S15

theorem group_051 : RS5.BandZeros ((57508986263 : ℝ) / 65536) ((57544306410 : ℝ) / 65536) 1016 := by
  have g0 := part_051_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_051_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_051_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_051_3
  exact g3
end RH1E6S15
open RH1E6S15 in
theorem solution : RS5.BandZeros ((57508986263 : ℝ) / 65536) ((57544306410 : ℝ) / 65536) 1016 := by
  apply RH1E6S15.group_051 <;> assumption
