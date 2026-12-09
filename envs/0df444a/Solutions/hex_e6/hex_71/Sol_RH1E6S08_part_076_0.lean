-- Prove2me | solution 1 for RH1E6S08.part_076_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T07:33:23.421213+00:00
-- url     : https://prove2.me/submissions/eabcf453-e974-485c-bc5a-4c9f8e6fddea

import Definitions.hex_30.hex_71.Def_RH1E6S08_D076_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S08

theorem band_0608 : RS5.BandZeros ((35575299089 : ℝ) / 65536) ((35579902790 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S08_0608.s0 RH1E6S08_0608.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S08_0608.s0 RH1E6S08_0608.rest = RH1E6S08_0608.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S08_0608.s0 :: RH1E6S08_0608.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S08_0608.s0.t = ((35575299089 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0608.s0]
  have e1 : RH1E6S08_0608.sL.t = ((35579902790 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0608.sL]
  rw [e0, e1] at h
  exact h

theorem band_0609 : RS5.BandZeros ((35579902790 : ℝ) / 65536) ((35584506882 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S08_0609.s0 RH1E6S08_0609.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S08_0609.s0 RH1E6S08_0609.rest = RH1E6S08_0609.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S08_0609.s0 :: RH1E6S08_0609.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S08_0609.s0.t = ((35579902790 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0609.s0]
  have e1 : RH1E6S08_0609.sL.t = ((35584506882 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0609.sL]
  rw [e0, e1] at h
  exact h

theorem part_076_0 : RS5.BandZeros ((35575299089 : ℝ) / 65536) ((35584506882 : ℝ) / 65536) 254 := by
  have g0 := band_0608
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0609
  exact g1

end RH1E6S08
open RH1E6S08 in
theorem solution : RS5.BandZeros ((35575299089 : ℝ) / 65536) ((35584506882 : ℝ) / 65536) 254 := by
  apply RH1E6S08.part_076_0 <;> assumption
