-- Prove2me | solution 1 for RH1E6S16.group_089
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T19:31:16.263518+00:00
-- url     : https://prove2.me/submissions/d101b405-f8ba-4cb3-a851-0cfa950e447f

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_b7.hex_ca.Thm_RH1E6S16_part_089_0
import Theorems.hex_84.hex_ab.Thm_RH1E6S16_part_089_1
import Theorems.hex_e5.hex_e1.Thm_RH1E6S16_part_089_2
import Theorems.hex_f4.hex_ad.Thm_RH1E6S16_part_089_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S16

theorem group_089 : RS5.BandZeros ((62111752872 : ℝ) / 65536) ((62146845417 : ℝ) / 65536) 1016 := by
  have g0 := part_089_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_089_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_089_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_089_3
  exact g3
end RH1E6S16
open RH1E6S16 in
theorem solution : RS5.BandZeros ((62111752872 : ℝ) / 65536) ((62146845417 : ℝ) / 65536) 1016 := by
  apply RH1E6S16.group_089 <;> assumption
