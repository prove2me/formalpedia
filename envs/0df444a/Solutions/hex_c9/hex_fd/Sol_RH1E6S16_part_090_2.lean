-- Prove2me | solution 1 for RH1E6S16.part_090_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T19:25:00.274188+00:00
-- url     : https://prove2.me/submissions/d4c96f86-cad4-4d01-a34c-dfe1326a012e

import Definitions.hex_66.hex_16.Def_RH1E6S16_D090_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S16

theorem band_0724 : RS5.BandZeros ((62164397124 : ℝ) / 65536) ((62168759329 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S16_0724.s0 RH1E6S16_0724.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S16_0724.s0 RH1E6S16_0724.rest = RH1E6S16_0724.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S16_0724.s0 :: RH1E6S16_0724.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S16_0724.s0.t = ((62164397124 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0724.s0]
  have e1 : RH1E6S16_0724.sL.t = ((62168759329 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0724.sL]
  rw [e0, e1] at h
  exact h

theorem band_0725 : RS5.BandZeros ((62168759329 : ℝ) / 65536) ((62173167925 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S16_0725.s0 RH1E6S16_0725.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S16_0725.s0 RH1E6S16_0725.rest = RH1E6S16_0725.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S16_0725.s0 :: RH1E6S16_0725.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S16_0725.s0.t = ((62168759329 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0725.s0]
  have e1 : RH1E6S16_0725.sL.t = ((62173167925 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0725.sL]
  rw [e0, e1] at h
  exact h

theorem part_090_2 : RS5.BandZeros ((62164397124 : ℝ) / 65536) ((62173167925 : ℝ) / 65536) 254 := by
  have g0 := band_0724
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0725
  exact g1

end RH1E6S16
open RH1E6S16 in
theorem solution : RS5.BandZeros ((62164397124 : ℝ) / 65536) ((62173167925 : ℝ) / 65536) 254 := by
  apply RH1E6S16.part_090_2 <;> assumption
