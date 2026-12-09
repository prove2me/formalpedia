-- Prove2me | solution 1 for RH1E6S07.part_017_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T23:43:05.036007+00:00
-- url     : https://prove2.me/submissions/fe725146-c606-448a-b727-39036a047856

import Definitions.hex_40.hex_92.Def_RH1E6S07_D017_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S07

theorem band_0142 : RS5.BandZeros ((30154809509 : ℝ) / 65536) ((30159468764 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S07_0142.s0 RH1E6S07_0142.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S07_0142.s0 RH1E6S07_0142.rest = RH1E6S07_0142.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S07_0142.s0 :: RH1E6S07_0142.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S07_0142.s0.t = ((30154809509 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S07_0142.s0]
  have e1 : RH1E6S07_0142.sL.t = ((30159468764 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S07_0142.sL]
  rw [e0, e1] at h
  exact h

theorem band_0143 : RS5.BandZeros ((30159468764 : ℝ) / 65536) ((30164122779 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S07_0143.s0 RH1E6S07_0143.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S07_0143.s0 RH1E6S07_0143.rest = RH1E6S07_0143.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S07_0143.s0 :: RH1E6S07_0143.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S07_0143.s0.t = ((30159468764 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S07_0143.s0]
  have e1 : RH1E6S07_0143.sL.t = ((30164122779 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S07_0143.sL]
  rw [e0, e1] at h
  exact h

theorem part_017_3 : RS5.BandZeros ((30154809509 : ℝ) / 65536) ((30164122779 : ℝ) / 65536) 254 := by
  have g0 := band_0142
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0143
  exact g1

end RH1E6S07
open RH1E6S07 in
theorem solution : RS5.BandZeros ((30154809509 : ℝ) / 65536) ((30164122779 : ℝ) / 65536) 254 := by
  apply RH1E6S07.part_017_3 <;> assumption
