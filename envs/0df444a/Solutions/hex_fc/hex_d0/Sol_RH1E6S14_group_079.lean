-- Prove2me | solution 1 for RH1E6S14.group_079
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T07:13:46.409416+00:00
-- url     : https://prove2.me/submissions/cb730265-c96b-4ee3-bc13-acfc86b8e833

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_5d.hex_2f.Thm_RH1E6S14_part_079_0
import Theorems.hex_4f.hex_37.Thm_RH1E6S14_part_079_1
import Theorems.hex_9d.hex_fd.Thm_RH1E6S14_part_079_2
import Theorems.hex_13.hex_48.Thm_RH1E6S14_part_079_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S14

theorem group_079 : RS5.BandZeros ((55234260218 : ℝ) / 65536) ((55269710783 : ℝ) / 65536) 1016 := by
  have g0 := part_079_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_079_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_079_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_079_3
  exact g3
end RH1E6S14
open RH1E6S14 in
theorem solution : RS5.BandZeros ((55234260218 : ℝ) / 65536) ((55269710783 : ℝ) / 65536) 1016 := by
  apply RH1E6S14.group_079 <;> assumption
