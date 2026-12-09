-- Prove2me | solution 1 for RH1E6S16.part_052_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T17:37:14.973033+00:00
-- url     : https://prove2.me/submissions/8c7f4c0d-6694-4980-a7a9-46927e172cca

import Definitions.hex_20.hex_ee.Def_RH1E6S16_D052_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S16

theorem band_0422 : RS5.BandZeros ((60838778693 : ℝ) / 65536) ((60843196666 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S16_0422.s0 RH1E6S16_0422.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S16_0422.s0 RH1E6S16_0422.rest = RH1E6S16_0422.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S16_0422.s0 :: RH1E6S16_0422.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S16_0422.s0.t = ((60838778693 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0422.s0]
  have e1 : RH1E6S16_0422.sL.t = ((60843196666 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0422.sL]
  rw [e0, e1] at h
  exact h

theorem band_0423 : RS5.BandZeros ((60843196666 : ℝ) / 65536) ((60847579995 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S16_0423.s0 RH1E6S16_0423.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S16_0423.s0 RH1E6S16_0423.rest = RH1E6S16_0423.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S16_0423.s0 :: RH1E6S16_0423.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S16_0423.s0.t = ((60843196666 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0423.s0]
  have e1 : RH1E6S16_0423.sL.t = ((60847579995 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0423.sL]
  rw [e0, e1] at h
  exact h

theorem part_052_3 : RS5.BandZeros ((60838778693 : ℝ) / 65536) ((60847579995 : ℝ) / 65536) 254 := by
  have g0 := band_0422
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0423
  exact g1

end RH1E6S16
open RH1E6S16 in
theorem solution : RS5.BandZeros ((60838778693 : ℝ) / 65536) ((60847579995 : ℝ) / 65536) 254 := by
  apply RH1E6S16.part_052_3 <;> assumption
