-- Prove2me | solution 1 for RH1E6S08.part_004_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T04:09:00.406517+00:00
-- url     : https://prove2.me/submissions/035d3cdf-1a36-4246-89a8-54f266110895

import Definitions.hex_9c.hex_08.Def_RH1E6S08_D004_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S08

theorem band_0036 : RS5.BandZeros ((32934813028 : ℝ) / 65536) ((32939463106 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S08_0036.s0 RH1E6S08_0036.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S08_0036.s0 RH1E6S08_0036.rest = RH1E6S08_0036.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S08_0036.s0 :: RH1E6S08_0036.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S08_0036.s0.t = ((32934813028 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0036.s0]
  have e1 : RH1E6S08_0036.sL.t = ((32939463106 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0036.sL]
  rw [e0, e1] at h
  exact h

theorem band_0037 : RS5.BandZeros ((32939463106 : ℝ) / 65536) ((32944086411 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S08_0037.s0 RH1E6S08_0037.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S08_0037.s0 RH1E6S08_0037.rest = RH1E6S08_0037.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S08_0037.s0 :: RH1E6S08_0037.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S08_0037.s0.t = ((32939463106 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0037.s0]
  have e1 : RH1E6S08_0037.sL.t = ((32944086411 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0037.sL]
  rw [e0, e1] at h
  exact h

theorem part_004_2 : RS5.BandZeros ((32934813028 : ℝ) / 65536) ((32944086411 : ℝ) / 65536) 254 := by
  have g0 := band_0036
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0037
  exact g1

end RH1E6S08
open RH1E6S08 in
theorem solution : RS5.BandZeros ((32934813028 : ℝ) / 65536) ((32944086411 : ℝ) / 65536) 254 := by
  apply RH1E6S08.part_004_2 <;> assumption
