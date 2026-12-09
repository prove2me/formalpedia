-- Prove2me | solution 1 for RH1E6S09.part_053_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T10:37:06.949502+00:00
-- url     : https://prove2.me/submissions/78a83c49-42c6-40c3-8330-2751bbc4d4de

import Definitions.hex_74.hex_1d.Def_RH1E6S09_D053_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S09

theorem band_0426 : RS5.BandZeros ((37997884305 : ℝ) / 65536) ((38002458530 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S09_0426.s0 RH1E6S09_0426.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S09_0426.s0 RH1E6S09_0426.rest = RH1E6S09_0426.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S09_0426.s0 :: RH1E6S09_0426.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S09_0426.s0.t = ((37997884305 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0426.s0]
  have e1 : RH1E6S09_0426.sL.t = ((38002458530 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0426.sL]
  rw [e0, e1] at h
  exact h

theorem band_0427 : RS5.BandZeros ((38002458530 : ℝ) / 65536) ((38007013157 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S09_0427.s0 RH1E6S09_0427.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S09_0427.s0 RH1E6S09_0427.rest = RH1E6S09_0427.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S09_0427.s0 :: RH1E6S09_0427.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S09_0427.s0.t = ((38002458530 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0427.s0]
  have e1 : RH1E6S09_0427.sL.t = ((38007013157 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0427.sL]
  rw [e0, e1] at h
  exact h

theorem part_053_1 : RS5.BandZeros ((37997884305 : ℝ) / 65536) ((38007013157 : ℝ) / 65536) 254 := by
  have g0 := band_0426
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0427
  exact g1

end RH1E6S09
open RH1E6S09 in
theorem solution : RS5.BandZeros ((37997884305 : ℝ) / 65536) ((38007013157 : ℝ) / 65536) 254 := by
  apply RH1E6S09.part_053_1 <;> assumption
