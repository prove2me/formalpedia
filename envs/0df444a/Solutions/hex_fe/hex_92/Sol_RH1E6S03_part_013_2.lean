-- Prove2me | solution 1 for RH1E6S03.part_013_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T05:46:00.612704+00:00
-- url     : https://prove2.me/submissions/cb8543d7-f8ea-49bd-a50a-32f99c545dd4

import Definitions.hex_72.hex_49.Def_RH1E6S03_D013_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S03

theorem band_0108 : RS5.BandZeros ((16916424083 : ℝ) / 65536) ((16921366095 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S03_0108.s0 RH1E6S03_0108.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S03_0108.s0 RH1E6S03_0108.rest = RH1E6S03_0108.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S03_0108.s0 :: RH1E6S03_0108.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S03_0108.s0.t = ((16916424083 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S03_0108.s0]
  have e1 : RH1E6S03_0108.sL.t = ((16921366095 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S03_0108.sL]
  rw [e0, e1] at h
  exact h

theorem band_0109 : RS5.BandZeros ((16921366095 : ℝ) / 65536) ((16926307971 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S03_0109.s0 RH1E6S03_0109.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S03_0109.s0 RH1E6S03_0109.rest = RH1E6S03_0109.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S03_0109.s0 :: RH1E6S03_0109.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S03_0109.s0.t = ((16921366095 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S03_0109.s0]
  have e1 : RH1E6S03_0109.sL.t = ((16926307971 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S03_0109.sL]
  rw [e0, e1] at h
  exact h

theorem part_013_2 : RS5.BandZeros ((16916424083 : ℝ) / 65536) ((16926307971 : ℝ) / 65536) 254 := by
  have g0 := band_0108
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0109
  exact g1

end RH1E6S03
open RH1E6S03 in
theorem solution : RS5.BandZeros ((16916424083 : ℝ) / 65536) ((16926307971 : ℝ) / 65536) 254 := by
  apply RH1E6S03.part_013_2 <;> assumption
