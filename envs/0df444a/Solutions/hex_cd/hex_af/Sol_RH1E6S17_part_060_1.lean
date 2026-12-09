-- Prove2me | solution 1 for RH1E6S17.part_060_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T22:57:52.123448+00:00
-- url     : https://prove2.me/submissions/91fdc4f5-df02-4802-8587-8042d4b6503f

import Definitions.hex_56.hex_7f.Def_RH1E6S17_D060_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S17

theorem band_0482 : RS5.BandZeros ((64369734971 : ℝ) / 65536) ((64374098995 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S17_0482.s0 RH1E6S17_0482.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S17_0482.s0 RH1E6S17_0482.rest = RH1E6S17_0482.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S17_0482.s0 :: RH1E6S17_0482.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S17_0482.s0.t = ((64369734971 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0482.s0]
  have e1 : RH1E6S17_0482.sL.t = ((64374098995 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0482.sL]
  rw [e0, e1] at h
  exact h

theorem band_0483 : RS5.BandZeros ((64374098995 : ℝ) / 65536) ((64378506031 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S17_0483.s0 RH1E6S17_0483.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S17_0483.s0 RH1E6S17_0483.rest = RH1E6S17_0483.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S17_0483.s0 :: RH1E6S17_0483.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S17_0483.s0.t = ((64374098995 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0483.s0]
  have e1 : RH1E6S17_0483.sL.t = ((64378506031 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S17_0483.sL]
  rw [e0, e1] at h
  exact h

theorem part_060_1 : RS5.BandZeros ((64369734971 : ℝ) / 65536) ((64378506031 : ℝ) / 65536) 254 := by
  have g0 := band_0482
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0483
  exact g1

end RH1E6S17
open RH1E6S17 in
theorem solution : RS5.BandZeros ((64369734971 : ℝ) / 65536) ((64378506031 : ℝ) / 65536) 254 := by
  apply RH1E6S17.part_060_1 <;> assumption
