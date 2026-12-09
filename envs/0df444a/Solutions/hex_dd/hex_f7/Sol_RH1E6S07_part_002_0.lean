-- Prove2me | solution 1 for RH1E6S07.part_002_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T22:57:40.890418+00:00
-- url     : https://prove2.me/submissions/e47e7b88-4e6e-4cf0-9db3-3fdde816361f

import Definitions.hex_16.hex_53.Def_RH1E6S07_D002_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S07

theorem band_0016 : RS5.BandZeros ((29566036557 : ℝ) / 65536) ((29570713415 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S07_0016.s0 RH1E6S07_0016.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S07_0016.s0 RH1E6S07_0016.rest = RH1E6S07_0016.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S07_0016.s0 :: RH1E6S07_0016.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S07_0016.s0.t = ((29566036557 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S07_0016.s0]
  have e1 : RH1E6S07_0016.sL.t = ((29570713415 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S07_0016.sL]
  rw [e0, e1] at h
  exact h

theorem band_0017 : RS5.BandZeros ((29570713415 : ℝ) / 65536) ((29575383272 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S07_0017.s0 RH1E6S07_0017.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S07_0017.s0 RH1E6S07_0017.rest = RH1E6S07_0017.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S07_0017.s0 :: RH1E6S07_0017.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S07_0017.s0.t = ((29570713415 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S07_0017.s0]
  have e1 : RH1E6S07_0017.sL.t = ((29575383272 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S07_0017.sL]
  rw [e0, e1] at h
  exact h

theorem part_002_0 : RS5.BandZeros ((29566036557 : ℝ) / 65536) ((29575383272 : ℝ) / 65536) 254 := by
  have g0 := band_0016
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0017
  exact g1

end RH1E6S07
open RH1E6S07 in
theorem solution : RS5.BandZeros ((29566036557 : ℝ) / 65536) ((29575383272 : ℝ) / 65536) 254 := by
  apply RH1E6S07.part_002_0 <;> assumption
