-- Prove2me | solution 1 for RH1E6S12.part_029_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T08:51:47.697993+00:00
-- url     : https://prove2.me/submissions/ed8359d2-3cd0-4614-adc0-c0c5f1071b9d

import Definitions.hex_7e.hex_94.Def_RH1E6S12_D029_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S12

theorem band_0234 : RS5.BandZeros ((46927215495 : ℝ) / 65536) ((46931698654 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S12_0234.s0 RH1E6S12_0234.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S12_0234.s0 RH1E6S12_0234.rest = RH1E6S12_0234.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S12_0234.s0 :: RH1E6S12_0234.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S12_0234.s0.t = ((46927215495 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S12_0234.s0]
  have e1 : RH1E6S12_0234.sL.t = ((46931698654 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S12_0234.sL]
  rw [e0, e1] at h
  exact h

theorem band_0235 : RS5.BandZeros ((46931698654 : ℝ) / 65536) ((46936191688 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S12_0235.s0 RH1E6S12_0235.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S12_0235.s0 RH1E6S12_0235.rest = RH1E6S12_0235.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S12_0235.s0 :: RH1E6S12_0235.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S12_0235.s0.t = ((46931698654 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S12_0235.s0]
  have e1 : RH1E6S12_0235.sL.t = ((46936191688 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S12_0235.sL]
  rw [e0, e1] at h
  exact h

theorem part_029_1 : RS5.BandZeros ((46927215495 : ℝ) / 65536) ((46936191688 : ℝ) / 65536) 254 := by
  have g0 := band_0234
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0235
  exact g1

end RH1E6S12
open RH1E6S12 in
theorem solution : RS5.BandZeros ((46927215495 : ℝ) / 65536) ((46936191688 : ℝ) / 65536) 254 := by
  apply RH1E6S12.part_029_1 <;> assumption
