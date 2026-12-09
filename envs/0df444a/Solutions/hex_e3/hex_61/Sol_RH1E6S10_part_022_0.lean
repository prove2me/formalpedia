-- Prove2me | solution 1 for RH1E6S10.part_022_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T22:18:13.680206+00:00
-- url     : https://prove2.me/submissions/baaf04c9-34d5-4350-bb19-8f6a17637ff0

import Definitions.hex_68.hex_d2.Def_RH1E6S10_D022_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S10

theorem band_0176 : RS5.BandZeros ((40123576838 : ℝ) / 65536) ((40128138351 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S10_0176.s0 RH1E6S10_0176.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S10_0176.s0 RH1E6S10_0176.rest = RH1E6S10_0176.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S10_0176.s0 :: RH1E6S10_0176.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S10_0176.s0.t = ((40123576838 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0176.s0]
  have e1 : RH1E6S10_0176.sL.t = ((40128138351 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0176.sL]
  rw [e0, e1] at h
  exact h

theorem band_0177 : RS5.BandZeros ((40128138351 : ℝ) / 65536) ((40132672934 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S10_0177.s0 RH1E6S10_0177.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S10_0177.s0 RH1E6S10_0177.rest = RH1E6S10_0177.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S10_0177.s0 :: RH1E6S10_0177.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S10_0177.s0.t = ((40128138351 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0177.s0]
  have e1 : RH1E6S10_0177.sL.t = ((40132672934 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0177.sL]
  rw [e0, e1] at h
  exact h

theorem part_022_0 : RS5.BandZeros ((40123576838 : ℝ) / 65536) ((40132672934 : ℝ) / 65536) 254 := by
  have g0 := band_0176
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0177
  exact g1

end RH1E6S10
open RH1E6S10 in
theorem solution : RS5.BandZeros ((40123576838 : ℝ) / 65536) ((40132672934 : ℝ) / 65536) 254 := by
  apply RH1E6S10.part_022_0 <;> assumption
