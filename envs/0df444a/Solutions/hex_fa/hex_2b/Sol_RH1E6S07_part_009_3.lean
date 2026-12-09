-- Prove2me | solution 1 for RH1E6S07.part_009_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T23:19:25.412965+00:00
-- url     : https://prove2.me/submissions/880c5623-4340-4a4d-8bd0-1abfa86f9334

import Definitions.hex_53.hex_cb.Def_RH1E6S07_D009_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S07

theorem band_0078 : RS5.BandZeros ((29855869026 : ℝ) / 65536) ((29860540730 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S07_0078.s0 RH1E6S07_0078.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S07_0078.s0 RH1E6S07_0078.rest = RH1E6S07_0078.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S07_0078.s0 :: RH1E6S07_0078.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S07_0078.s0.t = ((29855869026 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S07_0078.s0]
  have e1 : RH1E6S07_0078.sL.t = ((29860540730 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S07_0078.sL]
  rw [e0, e1] at h
  exact h

theorem band_0079 : RS5.BandZeros ((29860540730 : ℝ) / 65536) ((29865226459 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S07_0079.s0 RH1E6S07_0079.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S07_0079.s0 RH1E6S07_0079.rest = RH1E6S07_0079.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S07_0079.s0 :: RH1E6S07_0079.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S07_0079.s0.t = ((29860540730 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S07_0079.s0]
  have e1 : RH1E6S07_0079.sL.t = ((29865226459 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S07_0079.sL]
  rw [e0, e1] at h
  exact h

theorem part_009_3 : RS5.BandZeros ((29855869026 : ℝ) / 65536) ((29865226459 : ℝ) / 65536) 254 := by
  have g0 := band_0078
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0079
  exact g1

end RH1E6S07
open RH1E6S07 in
theorem solution : RS5.BandZeros ((29855869026 : ℝ) / 65536) ((29865226459 : ℝ) / 65536) 254 := by
  apply RH1E6S07.part_009_3 <;> assumption
