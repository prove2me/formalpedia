-- Prove2me | solution 1 for RH1E6S14.part_048_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T05:17:15.273312+00:00
-- url     : https://prove2.me/submissions/142bcbf5-8993-4d67-be09-d417d2544d89

import Definitions.hex_cd.hex_b6.Def_RH1E6S14_D048_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S14

theorem band_0384 : RS5.BandZeros ((54134879482 : ℝ) / 65536) ((54139311248 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S14_0384.s0 RH1E6S14_0384.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S14_0384.s0 RH1E6S14_0384.rest = RH1E6S14_0384.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S14_0384.s0 :: RH1E6S14_0384.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S14_0384.s0.t = ((54134879482 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0384.s0]
  have e1 : RH1E6S14_0384.sL.t = ((54139311248 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0384.sL]
  rw [e0, e1] at h
  exact h

theorem band_0385 : RS5.BandZeros ((54139311248 : ℝ) / 65536) ((54143749435 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S14_0385.s0 RH1E6S14_0385.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S14_0385.s0 RH1E6S14_0385.rest = RH1E6S14_0385.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S14_0385.s0 :: RH1E6S14_0385.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S14_0385.s0.t = ((54139311248 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0385.s0]
  have e1 : RH1E6S14_0385.sL.t = ((54143749435 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0385.sL]
  rw [e0, e1] at h
  exact h

theorem part_048_0 : RS5.BandZeros ((54134879482 : ℝ) / 65536) ((54143749435 : ℝ) / 65536) 254 := by
  have g0 := band_0384
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0385
  exact g1

end RH1E6S14
open RH1E6S14 in
theorem solution : RS5.BandZeros ((54134879482 : ℝ) / 65536) ((54143749435 : ℝ) / 65536) 254 := by
  apply RH1E6S14.part_048_0 <;> assumption
