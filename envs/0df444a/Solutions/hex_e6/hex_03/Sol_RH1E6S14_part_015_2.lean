-- Prove2me | solution 1 for RH1E6S14.part_015_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T03:23:36.467751+00:00
-- url     : https://prove2.me/submissions/45608df3-36b1-4832-ae6c-3323251af1a1

import Definitions.hex_14.hex_bb.Def_RH1E6S14_D015_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S14

theorem band_0124 : RS5.BandZeros ((52980213482 : ℝ) / 65536) ((52984653425 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S14_0124.s0 RH1E6S14_0124.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S14_0124.s0 RH1E6S14_0124.rest = RH1E6S14_0124.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S14_0124.s0 :: RH1E6S14_0124.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S14_0124.s0.t = ((52980213482 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0124.s0]
  have e1 : RH1E6S14_0124.sL.t = ((52984653425 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0124.sL]
  rw [e0, e1] at h
  exact h

theorem band_0125 : RS5.BandZeros ((52984653425 : ℝ) / 65536) ((52989113502 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S14_0125.s0 RH1E6S14_0125.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S14_0125.s0 RH1E6S14_0125.rest = RH1E6S14_0125.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S14_0125.s0 :: RH1E6S14_0125.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S14_0125.s0.t = ((52984653425 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0125.s0]
  have e1 : RH1E6S14_0125.sL.t = ((52989113502 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0125.sL]
  rw [e0, e1] at h
  exact h

theorem part_015_2 : RS5.BandZeros ((52980213482 : ℝ) / 65536) ((52989113502 : ℝ) / 65536) 254 := by
  have g0 := band_0124
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0125
  exact g1

end RH1E6S14
open RH1E6S14 in
theorem solution : RS5.BandZeros ((52980213482 : ℝ) / 65536) ((52989113502 : ℝ) / 65536) 254 := by
  apply RH1E6S14.part_015_2 <;> assumption
