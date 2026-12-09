-- Prove2me | solution 1 for RH1E6S12.group_085
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T17:39:10.780224+00:00
-- url     : https://prove2.me/submissions/9adf1a77-bb11-4574-ae9e-9a99cea22470

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_d8.hex_da.Thm_RH1E6S12_part_085_0
import Theorems.hex_13.hex_98.Thm_RH1E6S12_part_085_1
import Theorems.hex_3e.hex_c0.Thm_RH1E6S12_part_085_2
import Theorems.hex_a6.hex_28.Thm_RH1E6S12_part_085_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S12

theorem group_085 : RS5.BandZeros ((48926752678 : ℝ) / 65536) ((48962532956 : ℝ) / 65536) 1016 := by
  have g0 := part_085_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_085_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_085_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_085_3
  exact g3
end RH1E6S12
open RH1E6S12 in
theorem solution : RS5.BandZeros ((48926752678 : ℝ) / 65536) ((48962532956 : ℝ) / 65536) 1016 := by
  apply RH1E6S12.group_085 <;> assumption
