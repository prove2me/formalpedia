-- Prove2me | solution 1 for RH1E6S05.part_073_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T16:10:29.112187+00:00
-- url     : https://prove2.me/submissions/1c94322c-87e1-4b07-86c8-6bc438437c39

import Definitions.hex_c0.hex_63.Def_RH1E6S05_D073_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S05

theorem band_0586 : RS5.BandZeros ((25726996647 : ℝ) / 65536) ((25731732405 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S05_0586.s0 RH1E6S05_0586.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S05_0586.s0 RH1E6S05_0586.rest = RH1E6S05_0586.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S05_0586.s0 :: RH1E6S05_0586.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S05_0586.s0.t = ((25726996647 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S05_0586.s0]
  have e1 : RH1E6S05_0586.sL.t = ((25731732405 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S05_0586.sL]
  rw [e0, e1] at h
  exact h

theorem band_0587 : RS5.BandZeros ((25731732405 : ℝ) / 65536) ((25736458763 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S05_0587.s0 RH1E6S05_0587.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S05_0587.s0 RH1E6S05_0587.rest = RH1E6S05_0587.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S05_0587.s0 :: RH1E6S05_0587.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S05_0587.s0.t = ((25731732405 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S05_0587.s0]
  have e1 : RH1E6S05_0587.sL.t = ((25736458763 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S05_0587.sL]
  rw [e0, e1] at h
  exact h

theorem part_073_1 : RS5.BandZeros ((25726996647 : ℝ) / 65536) ((25736458763 : ℝ) / 65536) 254 := by
  have g0 := band_0586
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0587
  exact g1

end RH1E6S05
open RH1E6S05 in
theorem solution : RS5.BandZeros ((25726996647 : ℝ) / 65536) ((25736458763 : ℝ) / 65536) 254 := by
  apply RH1E6S05.part_073_1 <;> assumption
