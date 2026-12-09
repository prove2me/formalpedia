-- Prove2me | solution 1 for RH1E6S11.group_033
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T04:47:51.569633+00:00
-- url     : https://prove2.me/submissions/1ff1e57b-0ddc-4451-b7c6-1cbb7152e243

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_7d.hex_86.Thm_RH1E6S11_part_033_0
import Theorems.hex_10.hex_05.Thm_RH1E6S11_part_033_1
import Theorems.hex_68.hex_93.Thm_RH1E6S11_part_033_2
import Theorems.hex_84.hex_fb.Thm_RH1E6S11_part_033_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S11

theorem group_033 : RS5.BandZeros ((43792610108 : ℝ) / 65536) ((43828745182 : ℝ) / 65536) 1016 := by
  have g0 := part_033_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_033_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_033_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_033_3
  exact g3
end RH1E6S11
open RH1E6S11 in
theorem solution : RS5.BandZeros ((43792610108 : ℝ) / 65536) ((43828745182 : ℝ) / 65536) 1016 := by
  apply RH1E6S11.group_033 <;> assumption
