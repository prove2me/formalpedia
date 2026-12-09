-- Prove2me | solution 1 for RH1E6S17.part_080_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T00:05:23.961806+00:00
-- url     : https://prove2.me/submissions/718e8c3c-e3d5-4166-ad13-165c4b3f1d2d

import Definitions.hex_0d.hex_2b.Def_RH1E6S17_D080_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S17

theorem band_0642 : RS5.BandZeros ((65069032830 : ℝ) / 65536) ((65073435913 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S17_0642.s0 RH1E6S17_0642.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S17_0642.s0 RH1E6S17_0642.rest = RH1E6S17_0642.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S17_0642.s0 :: RH1E6S17_0642.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S17_0642.s0.t = ((65069032830 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0642.s0]
  have e1 : RH1E6S17_0642.sL.t = ((65073435913 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0642.sL]
  rw [e0, e1] at h
  exact h

theorem band_0643 : RS5.BandZeros ((65073435913 : ℝ) / 65536) ((65077795972 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S17_0643.s0 RH1E6S17_0643.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S17_0643.s0 RH1E6S17_0643.rest = RH1E6S17_0643.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S17_0643.s0 :: RH1E6S17_0643.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S17_0643.s0.t = ((65073435913 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0643.s0]
  have e1 : RH1E6S17_0643.sL.t = ((65077795972 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0643.sL]
  rw [e0, e1] at h
  exact h

theorem part_080_1 : RS5.BandZeros ((65069032830 : ℝ) / 65536) ((65077795972 : ℝ) / 65536) 254 := by
  have g0 := band_0642
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0643
  exact g1

end RH1E6S17
open RH1E6S17 in
theorem solution : RS5.BandZeros ((65069032830 : ℝ) / 65536) ((65077795972 : ℝ) / 65536) 254 := by
  apply RH1E6S17.part_080_1 <;> assumption
