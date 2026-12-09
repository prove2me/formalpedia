-- Prove2me | solution 1 for RH1E6S14.part_009_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T03:03:07.655896+00:00
-- url     : https://prove2.me/submissions/2051ceef-187b-455d-9dbc-d86fa6174571

import Definitions.hex_15.hex_5d.Def_RH1E6S14_D009_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S14

theorem band_0078 : RS5.BandZeros ((52775730340 : ℝ) / 65536) ((52780173937 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S14_0078.s0 RH1E6S14_0078.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S14_0078.s0 RH1E6S14_0078.rest = RH1E6S14_0078.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S14_0078.s0 :: RH1E6S14_0078.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S14_0078.s0.t = ((52775730340 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0078.s0]
  have e1 : RH1E6S14_0078.sL.t = ((52780173937 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0078.sL]
  rw [e0, e1] at h
  exact h

theorem band_0079 : RS5.BandZeros ((52780173937 : ℝ) / 65536) ((52784613133 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S14_0079.s0 RH1E6S14_0079.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S14_0079.s0 RH1E6S14_0079.rest = RH1E6S14_0079.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S14_0079.s0 :: RH1E6S14_0079.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S14_0079.s0.t = ((52780173937 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0079.s0]
  have e1 : RH1E6S14_0079.sL.t = ((52784613133 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0079.sL]
  rw [e0, e1] at h
  exact h

theorem part_009_3 : RS5.BandZeros ((52775730340 : ℝ) / 65536) ((52784613133 : ℝ) / 65536) 254 := by
  have g0 := band_0078
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0079
  exact g1

end RH1E6S14
open RH1E6S14 in
theorem solution : RS5.BandZeros ((52775730340 : ℝ) / 65536) ((52784613133 : ℝ) / 65536) 254 := by
  apply RH1E6S14.part_009_3 <;> assumption
