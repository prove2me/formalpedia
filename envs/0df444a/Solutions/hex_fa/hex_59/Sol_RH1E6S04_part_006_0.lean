-- Prove2me | solution 1 for RH1E6S04.part_006_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T08:35:58.460177+00:00
-- url     : https://prove2.me/submissions/d09d22f3-7015-44a6-bfa5-3c3c9a80ec0c

import Definitions.hex_56.hex_24.Def_RH1E6S04_D006_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S04

theorem band_0048 : RS5.BandZeros ((19893681997 : ℝ) / 65536) ((19898530647 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S04_0048.s0 RH1E6S04_0048.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S04_0048.s0 RH1E6S04_0048.rest = RH1E6S04_0048.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S04_0048.s0 :: RH1E6S04_0048.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S04_0048.s0.t = ((19893681997 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S04_0048.s0]
  have e1 : RH1E6S04_0048.sL.t = ((19898530647 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S04_0048.sL]
  rw [e0, e1] at h
  exact h

theorem band_0049 : RS5.BandZeros ((19898530647 : ℝ) / 65536) ((19903369644 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S04_0049.s0 RH1E6S04_0049.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S04_0049.s0 RH1E6S04_0049.rest = RH1E6S04_0049.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S04_0049.s0 :: RH1E6S04_0049.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S04_0049.s0.t = ((19898530647 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S04_0049.s0]
  have e1 : RH1E6S04_0049.sL.t = ((19903369644 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S04_0049.sL]
  rw [e0, e1] at h
  exact h

theorem part_006_0 : RS5.BandZeros ((19893681997 : ℝ) / 65536) ((19903369644 : ℝ) / 65536) 254 := by
  have g0 := band_0048
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0049
  exact g1

end RH1E6S04
open RH1E6S04 in
theorem solution : RS5.BandZeros ((19893681997 : ℝ) / 65536) ((19903369644 : ℝ) / 65536) 254 := by
  apply RH1E6S04.part_006_0 <;> assumption
