-- Prove2me | solution 1 for RH1E6S16.part_088_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T19:15:39.550384+00:00
-- url     : https://prove2.me/submissions/39b8c95c-f562-406c-a895-c5978f450ac0

import Definitions.hex_0b.hex_5d.Def_RH1E6S16_D088_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S16

theorem band_0706 : RS5.BandZeros ((62085449401 : ℝ) / 65536) ((62089823858 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S16_0706.s0 RH1E6S16_0706.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S16_0706.s0 RH1E6S16_0706.rest = RH1E6S16_0706.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S16_0706.s0 :: RH1E6S16_0706.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S16_0706.s0.t = ((62085449401 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0706.s0]
  have e1 : RH1E6S16_0706.sL.t = ((62089823858 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0706.sL]
  rw [e0, e1] at h
  exact h

theorem band_0707 : RS5.BandZeros ((62089823858 : ℝ) / 65536) ((62094218346 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S16_0707.s0 RH1E6S16_0707.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S16_0707.s0 RH1E6S16_0707.rest = RH1E6S16_0707.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S16_0707.s0 :: RH1E6S16_0707.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S16_0707.s0.t = ((62089823858 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0707.s0]
  have e1 : RH1E6S16_0707.sL.t = ((62094218346 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0707.sL]
  rw [e0, e1] at h
  exact h

theorem part_088_1 : RS5.BandZeros ((62085449401 : ℝ) / 65536) ((62094218346 : ℝ) / 65536) 254 := by
  have g0 := band_0706
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0707
  exact g1

end RH1E6S16
open RH1E6S16 in
theorem solution : RS5.BandZeros ((62085449401 : ℝ) / 65536) ((62094218346 : ℝ) / 65536) 254 := by
  apply RH1E6S16.part_088_1 <;> assumption
