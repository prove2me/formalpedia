-- Prove2me | solution 1 for RH1E6S04.part_033_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T09:37:59.372185+00:00
-- url     : https://prove2.me/submissions/4154f7b0-fc66-4cc5-b419-1431513aa525

import Definitions.hex_2d.hex_f8.Def_RH1E6S04_D033_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S04

theorem band_0264 : RS5.BandZeros ((20938492396 : ℝ) / 65536) ((20943327647 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S04_0264.s0 RH1E6S04_0264.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S04_0264.s0 RH1E6S04_0264.rest = RH1E6S04_0264.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S04_0264.s0 :: RH1E6S04_0264.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S04_0264.s0.t = ((20938492396 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S04_0264.s0]
  have e1 : RH1E6S04_0264.sL.t = ((20943327647 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S04_0264.sL]
  rw [e0, e1] at h
  exact h

theorem band_0265 : RS5.BandZeros ((20943327647 : ℝ) / 65536) ((20948134297 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S04_0265.s0 RH1E6S04_0265.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S04_0265.s0 RH1E6S04_0265.rest = RH1E6S04_0265.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S04_0265.s0 :: RH1E6S04_0265.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S04_0265.s0.t = ((20943327647 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S04_0265.s0]
  have e1 : RH1E6S04_0265.sL.t = ((20948134297 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S04_0265.sL]
  rw [e0, e1] at h
  exact h

theorem part_033_0 : RS5.BandZeros ((20938492396 : ℝ) / 65536) ((20948134297 : ℝ) / 65536) 254 := by
  have g0 := band_0264
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0265
  exact g1

end RH1E6S04
open RH1E6S04 in
theorem solution : RS5.BandZeros ((20938492396 : ℝ) / 65536) ((20948134297 : ℝ) / 65536) 254 := by
  apply RH1E6S04.part_033_0 <;> assumption
