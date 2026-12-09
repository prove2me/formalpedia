-- Prove2me | solution 1 for RH1E6S16.part_049_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T16:58:32.411534+00:00
-- url     : https://prove2.me/submissions/5c47a803-2f4c-4219-ba96-934e3e42191f

import Definitions.hex_22.hex_5a.Def_RH1E6S16_D049_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S16

theorem band_0396 : RS5.BandZeros ((60724558179 : ℝ) / 65536) ((60728955314 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S16_0396.s0 RH1E6S16_0396.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S16_0396.s0 RH1E6S16_0396.rest = RH1E6S16_0396.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S16_0396.s0 :: RH1E6S16_0396.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S16_0396.s0.t = ((60724558179 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0396.s0]
  have e1 : RH1E6S16_0396.sL.t = ((60728955314 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0396.sL]
  rw [e0, e1] at h
  exact h

theorem band_0397 : RS5.BandZeros ((60728955314 : ℝ) / 65536) ((60733353545 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S16_0397.s0 RH1E6S16_0397.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S16_0397.s0 RH1E6S16_0397.rest = RH1E6S16_0397.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S16_0397.s0 :: RH1E6S16_0397.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S16_0397.s0.t = ((60728955314 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0397.s0]
  have e1 : RH1E6S16_0397.sL.t = ((60733353545 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0397.sL]
  rw [e0, e1] at h
  exact h

theorem part_049_2 : RS5.BandZeros ((60724558179 : ℝ) / 65536) ((60733353545 : ℝ) / 65536) 254 := by
  have g0 := band_0396
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0397
  exact g1

end RH1E6S16
open RH1E6S16 in
theorem solution : RS5.BandZeros ((60724558179 : ℝ) / 65536) ((60733353545 : ℝ) / 65536) 254 := by
  apply RH1E6S16.part_049_2 <;> assumption
