-- Prove2me | solution 1 for RH1E6S11.group_008
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T03:37:40.321804+00:00
-- url     : https://prove2.me/submissions/8b2cba1b-4831-476a-ae93-e227c78dbcd0

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_ff.hex_36.Thm_RH1E6S11_part_008_0
import Theorems.hex_8f.hex_78.Thm_RH1E6S11_part_008_1
import Theorems.hex_f9.hex_e7.Thm_RH1E6S11_part_008_2
import Theorems.hex_f8.hex_f8.Thm_RH1E6S11_part_008_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S11

theorem group_008 : RS5.BandZeros ((42888175082 : ℝ) / 65536) ((42924384303 : ℝ) / 65536) 1016 := by
  have g0 := part_008_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_008_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_008_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_008_3
  exact g3
end RH1E6S11
open RH1E6S11 in
theorem solution : RS5.BandZeros ((42888175082 : ℝ) / 65536) ((42924384303 : ℝ) / 65536) 1016 := by
  apply RH1E6S11.group_008 <;> assumption
