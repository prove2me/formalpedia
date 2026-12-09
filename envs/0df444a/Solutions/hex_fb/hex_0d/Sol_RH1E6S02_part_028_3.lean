-- Prove2me | solution 1 for RH1E6S02.part_028_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T03:10:25.91205+00:00
-- url     : https://prove2.me/submissions/097685c1-44fb-4d1c-877d-898e1c887fc5

import Definitions.hex_0c.hex_ca.Def_RH1E6S02_D028_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S02

theorem band_0230 : RS5.BandZeros ((14262525724 : ℝ) / 65536) ((14267516503 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S02_0230.s0 RH1E6S02_0230.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S02_0230.s0 RH1E6S02_0230.rest = RH1E6S02_0230.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S02_0230.s0 :: RH1E6S02_0230.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S02_0230.s0.t = ((14262525724 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S02_0230.s0]
  have e1 : RH1E6S02_0230.sL.t = ((14267516503 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S02_0230.sL]
  rw [e0, e1] at h
  exact h

theorem band_0231 : RS5.BandZeros ((14267516503 : ℝ) / 65536) ((14272531522 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S02_0231.s0 RH1E6S02_0231.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S02_0231.s0 RH1E6S02_0231.rest = RH1E6S02_0231.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S02_0231.s0 :: RH1E6S02_0231.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S02_0231.s0.t = ((14267516503 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S02_0231.s0]
  have e1 : RH1E6S02_0231.sL.t = ((14272531522 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S02_0231.sL]
  rw [e0, e1] at h
  exact h

theorem part_028_3 : RS5.BandZeros ((14262525724 : ℝ) / 65536) ((14272531522 : ℝ) / 65536) 254 := by
  have g0 := band_0230
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0231
  exact g1

end RH1E6S02
open RH1E6S02 in
theorem solution : RS5.BandZeros ((14262525724 : ℝ) / 65536) ((14272531522 : ℝ) / 65536) 254 := by
  apply RH1E6S02.part_028_3 <;> assumption
