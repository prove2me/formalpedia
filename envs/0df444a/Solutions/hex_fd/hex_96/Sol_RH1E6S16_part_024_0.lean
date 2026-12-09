-- Prove2me | solution 1 for RH1E6S16.part_024_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T15:23:41.134191+00:00
-- url     : https://prove2.me/submissions/fde8cd20-8af7-4970-978d-ade0da3688bd

import Definitions.hex_c5.hex_8c.Def_RH1E6S16_D024_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S16

theorem band_0192 : RS5.BandZeros ((59827607585 : ℝ) / 65536) ((59832019022 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S16_0192.s0 RH1E6S16_0192.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S16_0192.s0 RH1E6S16_0192.rest = RH1E6S16_0192.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S16_0192.s0 :: RH1E6S16_0192.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S16_0192.s0.t = ((59827607585 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0192.s0]
  have e1 : RH1E6S16_0192.sL.t = ((59832019022 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0192.sL]
  rw [e0, e1] at h
  exact h

theorem band_0193 : RS5.BandZeros ((59832019022 : ℝ) / 65536) ((59836409440 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S16_0193.s0 RH1E6S16_0193.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S16_0193.s0 RH1E6S16_0193.rest = RH1E6S16_0193.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S16_0193.s0 :: RH1E6S16_0193.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S16_0193.s0.t = ((59832019022 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0193.s0]
  have e1 : RH1E6S16_0193.sL.t = ((59836409440 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0193.sL]
  rw [e0, e1] at h
  exact h

theorem part_024_0 : RS5.BandZeros ((59827607585 : ℝ) / 65536) ((59836409440 : ℝ) / 65536) 254 := by
  have g0 := band_0192
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0193
  exact g1

end RH1E6S16
open RH1E6S16 in
theorem solution : RS5.BandZeros ((59827607585 : ℝ) / 65536) ((59836409440 : ℝ) / 65536) 254 := by
  apply RH1E6S16.part_024_0 <;> assumption
