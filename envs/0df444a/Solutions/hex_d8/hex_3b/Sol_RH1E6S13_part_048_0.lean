-- Prove2me | solution 1 for RH1E6S13.part_048_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T23:24:10.146159+00:00
-- url     : https://prove2.me/submissions/51100fdf-a4b9-4f57-a0e0-58b5bf029a55

import Definitions.hex_e0.hex_ff.Def_RH1E6S13_D048_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S13

theorem band_0384 : RS5.BandZeros ((50867294590 : ℝ) / 65536) ((50871772580 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S13_0384.s0 RH1E6S13_0384.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S13_0384.s0 RH1E6S13_0384.rest = RH1E6S13_0384.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S13_0384.s0 :: RH1E6S13_0384.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S13_0384.s0.t = ((50867294590 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0384.s0]
  have e1 : RH1E6S13_0384.sL.t = ((50871772580 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0384.sL]
  rw [e0, e1] at h
  exact h

theorem band_0385 : RS5.BandZeros ((50871772580 : ℝ) / 65536) ((50876232976 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S13_0385.s0 RH1E6S13_0385.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S13_0385.s0 RH1E6S13_0385.rest = RH1E6S13_0385.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S13_0385.s0 :: RH1E6S13_0385.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S13_0385.s0.t = ((50871772580 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0385.s0]
  have e1 : RH1E6S13_0385.sL.t = ((50876232976 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0385.sL]
  rw [e0, e1] at h
  exact h

theorem part_048_0 : RS5.BandZeros ((50867294590 : ℝ) / 65536) ((50876232976 : ℝ) / 65536) 254 := by
  have g0 := band_0384
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0385
  exact g1

end RH1E6S13
open RH1E6S13 in
theorem solution : RS5.BandZeros ((50867294590 : ℝ) / 65536) ((50876232976 : ℝ) / 65536) 254 := by
  apply RH1E6S13.part_048_0 <;> assumption
