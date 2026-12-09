-- Prove2me | solution 1 for RH1E6S11.part_086_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T07:10:13.653532+00:00
-- url     : https://prove2.me/submissions/a04ae0fe-3a6b-4f1f-bdd9-8e2e3f7b3742

import Definitions.hex_3d.hex_1a.Def_RH1E6S11_D086_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S11

theorem band_0692 : RS5.BandZeros ((45722759215 : ℝ) / 65536) ((45727260579 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S11_0692.s0 RH1E6S11_0692.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S11_0692.s0 RH1E6S11_0692.rest = RH1E6S11_0692.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S11_0692.s0 :: RH1E6S11_0692.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S11_0692.s0.t = ((45722759215 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S11_0692.s0]
  have e1 : RH1E6S11_0692.sL.t = ((45727260579 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S11_0692.sL]
  rw [e0, e1] at h
  exact h

theorem band_0693 : RS5.BandZeros ((45727260579 : ℝ) / 65536) ((45731761905 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S11_0693.s0 RH1E6S11_0693.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S11_0693.s0 RH1E6S11_0693.rest = RH1E6S11_0693.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S11_0693.s0 :: RH1E6S11_0693.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S11_0693.s0.t = ((45727260579 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S11_0693.s0]
  have e1 : RH1E6S11_0693.sL.t = ((45731761905 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S11_0693.sL]
  rw [e0, e1] at h
  exact h

theorem part_086_2 : RS5.BandZeros ((45722759215 : ℝ) / 65536) ((45731761905 : ℝ) / 65536) 254 := by
  have g0 := band_0692
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0693
  exact g1

end RH1E6S11
open RH1E6S11 in
theorem solution : RS5.BandZeros ((45722759215 : ℝ) / 65536) ((45731761905 : ℝ) / 65536) 254 := by
  apply RH1E6S11.part_086_2 <;> assumption
