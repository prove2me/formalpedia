-- Prove2me | solution 1 for RH1E6S08.part_080_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T07:45:04.126233+00:00
-- url     : https://prove2.me/submissions/8824e922-44a0-480b-abfe-c930e16075d0

import Definitions.hex_df.hex_25.Def_RH1E6S08_D080_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S08

theorem band_0642 : RS5.BandZeros ((35731677511 : ℝ) / 65536) ((35736294577 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S08_0642.s0 RH1E6S08_0642.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S08_0642.s0 RH1E6S08_0642.rest = RH1E6S08_0642.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S08_0642.s0 :: RH1E6S08_0642.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S08_0642.s0.t = ((35731677511 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0642.s0]
  have e1 : RH1E6S08_0642.sL.t = ((35736294577 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0642.sL]
  rw [e0, e1] at h
  exact h

theorem band_0643 : RS5.BandZeros ((35736294577 : ℝ) / 65536) ((35740895202 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S08_0643.s0 RH1E6S08_0643.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S08_0643.s0 RH1E6S08_0643.rest = RH1E6S08_0643.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S08_0643.s0 :: RH1E6S08_0643.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S08_0643.s0.t = ((35736294577 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0643.s0]
  have e1 : RH1E6S08_0643.sL.t = ((35740895202 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0643.sL]
  rw [e0, e1] at h
  exact h

theorem part_080_1 : RS5.BandZeros ((35731677511 : ℝ) / 65536) ((35740895202 : ℝ) / 65536) 254 := by
  have g0 := band_0642
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0643
  exact g1

end RH1E6S08
open RH1E6S08 in
theorem solution : RS5.BandZeros ((35731677511 : ℝ) / 65536) ((35740895202 : ℝ) / 65536) 254 := by
  apply RH1E6S08.part_080_1 <;> assumption
