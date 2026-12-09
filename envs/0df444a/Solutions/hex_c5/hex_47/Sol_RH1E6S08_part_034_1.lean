-- Prove2me | solution 1 for RH1E6S08.part_034_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T05:40:43.222751+00:00
-- url     : https://prove2.me/submissions/fd53b3ae-ac80-4d22-a810-cea0ab3fdbfb

import Definitions.hex_aa.hex_96.Def_RH1E6S08_D034_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S08

theorem band_0274 : RS5.BandZeros ((34035662412 : ℝ) / 65536) ((34040292722 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S08_0274.s0 RH1E6S08_0274.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S08_0274.s0 RH1E6S08_0274.rest = RH1E6S08_0274.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S08_0274.s0 :: RH1E6S08_0274.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S08_0274.s0.t = ((34035662412 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0274.s0]
  have e1 : RH1E6S08_0274.sL.t = ((34040292722 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0274.sL]
  rw [e0, e1] at h
  exact h

theorem band_0275 : RS5.BandZeros ((34040292722 : ℝ) / 65536) ((34044902881 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S08_0275.s0 RH1E6S08_0275.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S08_0275.s0 RH1E6S08_0275.rest = RH1E6S08_0275.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S08_0275.s0 :: RH1E6S08_0275.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S08_0275.s0.t = ((34040292722 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0275.s0]
  have e1 : RH1E6S08_0275.sL.t = ((34044902881 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0275.sL]
  rw [e0, e1] at h
  exact h

theorem part_034_1 : RS5.BandZeros ((34035662412 : ℝ) / 65536) ((34044902881 : ℝ) / 65536) 254 := by
  have g0 := band_0274
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0275
  exact g1

end RH1E6S08
open RH1E6S08 in
theorem solution : RS5.BandZeros ((34035662412 : ℝ) / 65536) ((34044902881 : ℝ) / 65536) 254 := by
  apply RH1E6S08.part_034_1 <;> assumption
