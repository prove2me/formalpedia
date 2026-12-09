-- Prove2me | solution 1 for RH1E6S03.part_026_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T06:13:05.899497+00:00
-- url     : https://prove2.me/submissions/693d234d-ea63-4a1f-8ba1-c53ecebd24af

import Definitions.hex_04.hex_1e.Def_RH1E6S03_D026_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S03

theorem band_0208 : RS5.BandZeros ((17408047350 : ℝ) / 65536) ((17412956745 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S03_0208.s0 RH1E6S03_0208.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S03_0208.s0 RH1E6S03_0208.rest = RH1E6S03_0208.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S03_0208.s0 :: RH1E6S03_0208.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S03_0208.s0.t = ((17408047350 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S03_0208.s0]
  have e1 : RH1E6S03_0208.sL.t = ((17412956745 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S03_0208.sL]
  rw [e0, e1] at h
  exact h

theorem band_0209 : RS5.BandZeros ((17412956745 : ℝ) / 65536) ((17417856346 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S03_0209.s0 RH1E6S03_0209.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S03_0209.s0 RH1E6S03_0209.rest = RH1E6S03_0209.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S03_0209.s0 :: RH1E6S03_0209.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S03_0209.s0.t = ((17412956745 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S03_0209.s0]
  have e1 : RH1E6S03_0209.sL.t = ((17417856346 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S03_0209.sL]
  rw [e0, e1] at h
  exact h

theorem part_026_0 : RS5.BandZeros ((17408047350 : ℝ) / 65536) ((17417856346 : ℝ) / 65536) 254 := by
  have g0 := band_0208
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0209
  exact g1

end RH1E6S03
open RH1E6S03 in
theorem solution : RS5.BandZeros ((17408047350 : ℝ) / 65536) ((17417856346 : ℝ) / 65536) 254 := by
  apply RH1E6S03.part_026_0 <;> assumption
