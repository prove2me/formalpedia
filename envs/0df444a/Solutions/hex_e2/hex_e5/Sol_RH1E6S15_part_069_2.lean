-- Prove2me | solution 1 for RH1E6S15.part_069_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T12:09:43.329114+00:00
-- url     : https://prove2.me/submissions/70c8d8e1-35f8-43df-875d-e2e9104a2a7b

import Definitions.hex_a5.hex_5e.Def_RH1E6S15_D069_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S15

theorem band_0556 : RS5.BandZeros ((58161983804 : ℝ) / 65536) ((58166392141 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S15_0556.s0 RH1E6S15_0556.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S15_0556.s0 RH1E6S15_0556.rest = RH1E6S15_0556.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S15_0556.s0 :: RH1E6S15_0556.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S15_0556.s0.t = ((58161983804 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S15_0556.s0]
  have e1 : RH1E6S15_0556.sL.t = ((58166392141 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S15_0556.sL]
  rw [e0, e1] at h
  exact h

theorem band_0557 : RS5.BandZeros ((58166392141 : ℝ) / 65536) ((58170792003 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S15_0557.s0 RH1E6S15_0557.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S15_0557.s0 RH1E6S15_0557.rest = RH1E6S15_0557.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S15_0557.s0 :: RH1E6S15_0557.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S15_0557.s0.t = ((58166392141 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S15_0557.s0]
  have e1 : RH1E6S15_0557.sL.t = ((58170792003 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S15_0557.sL]
  rw [e0, e1] at h
  exact h

theorem part_069_2 : RS5.BandZeros ((58161983804 : ℝ) / 65536) ((58170792003 : ℝ) / 65536) 254 := by
  have g0 := band_0556
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0557
  exact g1

end RH1E6S15
open RH1E6S15 in
theorem solution : RS5.BandZeros ((58161983804 : ℝ) / 65536) ((58170792003 : ℝ) / 65536) 254 := by
  apply RH1E6S15.part_069_2 <;> assumption
