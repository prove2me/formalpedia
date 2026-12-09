-- Prove2me | solution 1 for RH1E6S05.group_020
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T13:03:35.576215+00:00
-- url     : https://prove2.me/submissions/0e56e361-ad86-4377-81d6-6597bd4f2fdc

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_60.hex_8a.Thm_RH1E6S05_part_020_0
import Theorems.hex_91.hex_53.Thm_RH1E6S05_part_020_1
import Theorems.hex_60.hex_1a.Thm_RH1E6S05_part_020_2
import Theorems.hex_6a.hex_5f.Thm_RH1E6S05_part_020_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S05

theorem group_020 : RS5.BandZeros ((23702142857 : ℝ) / 65536) ((23740291014 : ℝ) / 65536) 1016 := by
  have g0 := part_020_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_020_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_020_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_020_3
  exact g3
end RH1E6S05
open RH1E6S05 in
theorem solution : RS5.BandZeros ((23702142857 : ℝ) / 65536) ((23740291014 : ℝ) / 65536) 1016 := by
  apply RH1E6S05.group_020 <;> assumption
