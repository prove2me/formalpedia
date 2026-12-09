-- Prove2me | solution 1 for RH1E6S13.group_071
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T01:19:00.75049+00:00
-- url     : https://prove2.me/submissions/24228646-f091-43af-9137-3b776ef51faf

import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_9a.hex_7d.Thm_RH1E6S13_part_071_0
import Theorems.hex_df.hex_e1.Thm_RH1E6S13_part_071_1
import Theorems.hex_7a.hex_f0.Thm_RH1E6S13_part_071_2
import Theorems.hex_2c.hex_d1.Thm_RH1E6S13_part_071_3
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S13

theorem group_071 : RS5.BandZeros ((51687473267 : ℝ) / 65536) ((51723107174 : ℝ) / 65536) 1016 := by
  have g0 := part_071_0
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 part_071_1
  have g2 := RS5.BandZeros.glue (by norm_num) (by norm_num) g1 part_071_2
  have g3 := RS5.BandZeros.glue (by norm_num) (by norm_num) g2 part_071_3
  exact g3
end RH1E6S13
open RH1E6S13 in
theorem solution : RS5.BandZeros ((51687473267 : ℝ) / 65536) ((51723107174 : ℝ) / 65536) 1016 := by
  apply RH1E6S13.group_071 <;> assumption
