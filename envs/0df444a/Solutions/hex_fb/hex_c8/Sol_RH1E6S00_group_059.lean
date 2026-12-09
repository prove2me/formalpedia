-- Prove2me | solution 1 for RH1E6S00.group_059
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-19T22:54:45.999058+00:00
-- url     : https://prove2.me/submissions/c79321ad-58d5-4d2c-b218-9bed464dc3ad

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_4a.hex_bc.Thm_RH1E6S00_part_059_0
import Theorems.hex_de.hex_2b.Thm_RH1E6S00_part_059_1
import Theorems.hex_0c.hex_09.Thm_RH1E6S00_part_059_2
import Theorems.hex_c5.hex_f0.Thm_RH1E6S00_part_059_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S00

theorem group_059 : RS5.BandZeros ((9060614313 : ℝ) / 65536) ((9102476172 : ℝ) / 65536) 1016 := by
  have g0 := part_059_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_059_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_059_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_059_3
  exact g3
end RH1E6S00
open RH1E6S00 in
theorem solution : RS5.BandZeros ((9060614313 : ℝ) / 65536) ((9102476172 : ℝ) / 65536) 1016 := by
  apply RH1E6S00.group_059 <;> assumption
