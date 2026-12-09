-- Prove2me | solution 1 for RH1E6S09.group_026
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T09:31:54.488162+00:00
-- url     : https://prove2.me/submissions/d999b1c5-d9fa-4f2b-a157-9cb3c0ae9820

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_45.hex_41.Thm_RH1E6S09_part_026_0
import Theorems.hex_66.hex_0b.Thm_RH1E6S09_part_026_1
import Theorems.hex_78.hex_ff.Thm_RH1E6S09_part_026_2
import Theorems.hex_68.hex_0e.Thm_RH1E6S09_part_026_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S09

theorem group_026 : RS5.BandZeros ((36999528153 : ℝ) / 65536) ((37036213973 : ℝ) / 65536) 1016 := by
  have g0 := part_026_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_026_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_026_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_026_3
  exact g3
end RH1E6S09
open RH1E6S09 in
theorem solution : RS5.BandZeros ((36999528153 : ℝ) / 65536) ((37036213973 : ℝ) / 65536) 1016 := by
  apply RH1E6S09.group_026 <;> assumption
