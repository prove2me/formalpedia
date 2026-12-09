-- Prove2me | solution 1 for RH1E6S15.group_019
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T09:12:28.686658+00:00
-- url     : https://prove2.me/submissions/55685b74-0a6d-41c6-859b-2d0eddc998d2

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_6d.hex_fb.Thm_RH1E6S15_part_019_0
import Theorems.hex_f4.hex_cf.Thm_RH1E6S15_part_019_1
import Theorems.hex_36.hex_c0.Thm_RH1E6S15_part_019_2
import Theorems.hex_fd.hex_b4.Thm_RH1E6S15_part_019_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S15

theorem group_019 : RS5.BandZeros ((56377997838 : ℝ) / 65536) ((56413364620 : ℝ) / 65536) 1016 := by
  have g0 := part_019_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_019_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_019_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_019_3
  exact g3
end RH1E6S15
open RH1E6S15 in
theorem solution : RS5.BandZeros ((56377997838 : ℝ) / 65536) ((56413364620 : ℝ) / 65536) 1016 := by
  apply RH1E6S15.group_019 <;> assumption
