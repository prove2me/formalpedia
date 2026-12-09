-- Prove2me | solution 1 for RH1E6S13.group_038
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T22:58:59.586393+00:00
-- url     : https://prove2.me/submissions/8b008a92-0957-47ef-a817-6a7899a18bcb

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_4d.hex_db.Thm_RH1E6S13_part_038_0
import Theorems.hex_1e.hex_69.Thm_RH1E6S13_part_038_1
import Theorems.hex_1d.hex_fb.Thm_RH1E6S13_part_038_2
import Theorems.hex_4e.hex_69.Thm_RH1E6S13_part_038_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S13

theorem group_038 : RS5.BandZeros ((50510369402 : ℝ) / 65536) ((50546073338 : ℝ) / 65536) 1016 := by
  have g0 := part_038_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_038_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_038_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_038_3
  exact g3
end RH1E6S13
open RH1E6S13 in
theorem solution : RS5.BandZeros ((50510369402 : ℝ) / 65536) ((50546073338 : ℝ) / 65536) 1016 := by
  apply RH1E6S13.group_038 <;> assumption
