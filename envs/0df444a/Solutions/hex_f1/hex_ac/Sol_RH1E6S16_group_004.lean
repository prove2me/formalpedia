-- Prove2me | solution 1 for RH1E6S16.group_004
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T14:20:46.67055+00:00
-- url     : https://prove2.me/submissions/946e0c6f-5e34-4abf-be5a-5d80ebde4f15

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_4f.hex_8e.Thm_RH1E6S16_part_004_0
import Theorems.hex_a8.hex_fd.Thm_RH1E6S16_part_004_1
import Theorems.hex_12.hex_db.Thm_RH1E6S16_part_004_2
import Theorems.hex_4b.hex_15.Thm_RH1E6S16_part_004_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S16

theorem group_004 : RS5.BandZeros ((59123322756 : ℝ) / 65536) ((59158556892 : ℝ) / 65536) 1016 := by
  have g0 := part_004_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_004_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_004_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_004_3
  exact g3
end RH1E6S16
open RH1E6S16 in
theorem solution : RS5.BandZeros ((59123322756 : ℝ) / 65536) ((59158556892 : ℝ) / 65536) 1016 := by
  apply RH1E6S16.group_004 <;> assumption
