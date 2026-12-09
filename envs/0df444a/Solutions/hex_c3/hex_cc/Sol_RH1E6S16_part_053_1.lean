-- Prove2me | solution 1 for RH1E6S16.part_053_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T17:13:47.024166+00:00
-- url     : https://prove2.me/submissions/7535e404-c9ae-4cf3-bd1d-6b4d81abb34a

import Definitions.hex_3f.hex_2c.Def_RH1E6S16_D053_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S16

theorem band_0426 : RS5.BandZeros ((60856369246 : ℝ) / 65536) ((60860760512 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S16_0426.s0 RH1E6S16_0426.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S16_0426.s0 RH1E6S16_0426.rest = RH1E6S16_0426.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S16_0426.s0 :: RH1E6S16_0426.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S16_0426.s0.t = ((60856369246 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0426.s0]
  have e1 : RH1E6S16_0426.sL.t = ((60860760512 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0426.sL]
  rw [e0, e1] at h
  exact h

theorem band_0427 : RS5.BandZeros ((60860760512 : ℝ) / 65536) ((60865150373 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S16_0427.s0 RH1E6S16_0427.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S16_0427.s0 RH1E6S16_0427.rest = RH1E6S16_0427.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S16_0427.s0 :: RH1E6S16_0427.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S16_0427.s0.t = ((60860760512 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0427.s0]
  have e1 : RH1E6S16_0427.sL.t = ((60865150373 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0427.sL]
  rw [e0, e1] at h
  exact h

theorem part_053_1 : RS5.BandZeros ((60856369246 : ℝ) / 65536) ((60865150373 : ℝ) / 65536) 254 := by
  have g0 := band_0426
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0427
  exact g1

end RH1E6S16
open RH1E6S16 in
theorem solution : RS5.BandZeros ((60856369246 : ℝ) / 65536) ((60865150373 : ℝ) / 65536) 254 := by
  apply RH1E6S16.part_053_1 <;> assumption
