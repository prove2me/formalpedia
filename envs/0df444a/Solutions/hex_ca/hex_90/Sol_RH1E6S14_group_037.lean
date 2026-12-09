-- Prove2me | solution 1 for RH1E6S14.group_037
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T04:56:02.929734+00:00
-- url     : https://prove2.me/submissions/681bee57-4412-4601-9363-00120f0b9532

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_f8.hex_12.Thm_RH1E6S14_part_037_0
import Theorems.hex_d1.hex_72.Thm_RH1E6S14_part_037_1
import Theorems.hex_ad.hex_58.Thm_RH1E6S14_part_037_2
import Theorems.hex_55.hex_f4.Thm_RH1E6S14_part_037_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S14

theorem group_037 : RS5.BandZeros ((53744299786 : ℝ) / 65536) ((53779825043 : ℝ) / 65536) 1016 := by
  have g0 := part_037_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_037_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_037_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_037_3
  exact g3
end RH1E6S14
open RH1E6S14 in
theorem solution : RS5.BandZeros ((53744299786 : ℝ) / 65536) ((53779825043 : ℝ) / 65536) 1016 := by
  apply RH1E6S14.group_037 <;> assumption
