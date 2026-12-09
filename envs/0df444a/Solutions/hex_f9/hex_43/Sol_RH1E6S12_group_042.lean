-- Prove2me | solution 1 for RH1E6S12.group_042
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T09:38:51.034475+00:00
-- url     : https://prove2.me/submissions/2720466f-84bc-41f3-89f0-ee0244e4276e

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_79.hex_f9.Thm_RH1E6S12_part_042_0
import Theorems.hex_0c.hex_65.Thm_RH1E6S12_part_042_1
import Theorems.hex_e4.hex_d8.Thm_RH1E6S12_part_042_2
import Theorems.hex_55.hex_9e.Thm_RH1E6S12_part_042_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S12

theorem group_042 : RS5.BandZeros ((47385146034 : ℝ) / 65536) ((47421024307 : ℝ) / 65536) 1016 := by
  have g0 := part_042_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_042_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_042_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_042_3
  exact g3
end RH1E6S12
open RH1E6S12 in
theorem solution : RS5.BandZeros ((47385146034 : ℝ) / 65536) ((47421024307 : ℝ) / 65536) 1016 := by
  apply RH1E6S12.group_042 <;> assumption
