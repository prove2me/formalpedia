-- Prove2me | solution 1 for RH1E6S04.part_069_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T11:00:33.61329+00:00
-- url     : https://prove2.me/submissions/8145d0b1-e01a-45ef-b097-8d19cd334a7b

import Definitions.hex_e7.hex_d1.Def_RH1E6S04_D069_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S04

theorem band_0554 : RS5.BandZeros ((22333777392 : ℝ) / 65536) ((22338584032 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S04_0554.s0 RH1E6S04_0554.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S04_0554.s0 RH1E6S04_0554.rest = RH1E6S04_0554.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S04_0554.s0 :: RH1E6S04_0554.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S04_0554.s0.t = ((22333777392 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S04_0554.s0]
  have e1 : RH1E6S04_0554.sL.t = ((22338584032 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S04_0554.sL]
  rw [e0, e1] at h
  exact h

theorem band_0555 : RS5.BandZeros ((22338584032 : ℝ) / 65536) ((22343362248 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S04_0555.s0 RH1E6S04_0555.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S04_0555.s0 RH1E6S04_0555.rest = RH1E6S04_0555.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S04_0555.s0 :: RH1E6S04_0555.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S04_0555.s0.t = ((22338584032 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S04_0555.s0]
  have e1 : RH1E6S04_0555.sL.t = ((22343362248 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S04_0555.sL]
  rw [e0, e1] at h
  exact h

theorem part_069_1 : RS5.BandZeros ((22333777392 : ℝ) / 65536) ((22343362248 : ℝ) / 65536) 254 := by
  have g0 := band_0554
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0555
  exact g1

end RH1E6S04
open RH1E6S04 in
theorem solution : RS5.BandZeros ((22333777392 : ℝ) / 65536) ((22343362248 : ℝ) / 65536) 254 := by
  apply RH1E6S04.part_069_1 <;> assumption
