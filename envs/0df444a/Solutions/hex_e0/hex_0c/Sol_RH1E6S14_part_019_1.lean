-- Prove2me | solution 1 for RH1E6S14.part_019_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T03:35:21.473249+00:00
-- url     : https://prove2.me/submissions/83cc693c-e954-4115-aa8f-5fbdefec6ada

import Definitions.hex_f1.hex_db.Def_RH1E6S14_D019_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S14

theorem band_0154 : RS5.BandZeros ((53113552058 : ℝ) / 65536) ((53118005110 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S14_0154.s0 RH1E6S14_0154.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S14_0154.s0 RH1E6S14_0154.rest = RH1E6S14_0154.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S14_0154.s0 :: RH1E6S14_0154.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S14_0154.s0.t = ((53113552058 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0154.s0]
  have e1 : RH1E6S14_0154.sL.t = ((53118005110 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0154.sL]
  rw [e0, e1] at h
  exact h

theorem band_0155 : RS5.BandZeros ((53118005110 : ℝ) / 65536) ((53122443973 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S14_0155.s0 RH1E6S14_0155.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S14_0155.s0 RH1E6S14_0155.rest = RH1E6S14_0155.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S14_0155.s0 :: RH1E6S14_0155.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S14_0155.s0.t = ((53118005110 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0155.s0]
  have e1 : RH1E6S14_0155.sL.t = ((53122443973 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0155.sL]
  rw [e0, e1] at h
  exact h

theorem part_019_1 : RS5.BandZeros ((53113552058 : ℝ) / 65536) ((53122443973 : ℝ) / 65536) 254 := by
  have g0 := band_0154
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0155
  exact g1

end RH1E6S14
open RH1E6S14 in
theorem solution : RS5.BandZeros ((53113552058 : ℝ) / 65536) ((53122443973 : ℝ) / 65536) 254 := by
  apply RH1E6S14.part_019_1 <;> assumption
