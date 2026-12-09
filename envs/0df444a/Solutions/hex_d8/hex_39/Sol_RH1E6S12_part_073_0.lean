-- Prove2me | solution 1 for RH1E6S12.part_073_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T16:50:12.828772+00:00
-- url     : https://prove2.me/submissions/57ae970b-729d-4de5-8460-607acfa5c9f8

import Definitions.hex_01.hex_5f.Def_RH1E6S12_D073_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S12

theorem band_0584 : RS5.BandZeros ((48496944767 : ℝ) / 65536) ((48501425846 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S12_0584.s0 RH1E6S12_0584.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S12_0584.s0 RH1E6S12_0584.rest = RH1E6S12_0584.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S12_0584.s0 :: RH1E6S12_0584.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S12_0584.s0.t = ((48496944767 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S12_0584.s0]
  have e1 : RH1E6S12_0584.sL.t = ((48501425846 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S12_0584.sL]
  rw [e0, e1] at h
  exact h

theorem band_0585 : RS5.BandZeros ((48501425846 : ℝ) / 65536) ((48505900067 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S12_0585.s0 RH1E6S12_0585.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S12_0585.s0 RH1E6S12_0585.rest = RH1E6S12_0585.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S12_0585.s0 :: RH1E6S12_0585.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S12_0585.s0.t = ((48501425846 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S12_0585.s0]
  have e1 : RH1E6S12_0585.sL.t = ((48505900067 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S12_0585.sL]
  rw [e0, e1] at h
  exact h

theorem part_073_0 : RS5.BandZeros ((48496944767 : ℝ) / 65536) ((48505900067 : ℝ) / 65536) 254 := by
  have g0 := band_0584
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0585
  exact g1

end RH1E6S12
open RH1E6S12 in
theorem solution : RS5.BandZeros ((48496944767 : ℝ) / 65536) ((48505900067 : ℝ) / 65536) 254 := by
  apply RH1E6S12.part_073_0 <;> assumption
