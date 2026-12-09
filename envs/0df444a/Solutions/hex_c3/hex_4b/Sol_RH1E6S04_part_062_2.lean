-- Prove2me | solution 1 for RH1E6S04.part_062_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T10:45:27.340935+00:00
-- url     : https://prove2.me/submissions/2fcc1e53-1e4b-435e-bb4a-70033ac93780

import Definitions.hex_b5.hex_58.Def_RH1E6S04_D062_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S04

theorem band_0500 : RS5.BandZeros ((22074587695 : ℝ) / 65536) ((22079380581 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S04_0500.s0 RH1E6S04_0500.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S04_0500.s0 RH1E6S04_0500.rest = RH1E6S04_0500.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S04_0500.s0 :: RH1E6S04_0500.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S04_0500.s0.t = ((22074587695 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S04_0500.s0]
  have e1 : RH1E6S04_0500.sL.t = ((22079380581 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S04_0500.sL]
  rw [e0, e1] at h
  exact h

theorem band_0501 : RS5.BandZeros ((22079380581 : ℝ) / 65536) ((22084182824 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S04_0501.s0 RH1E6S04_0501.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S04_0501.s0 RH1E6S04_0501.rest = RH1E6S04_0501.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S04_0501.s0 :: RH1E6S04_0501.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S04_0501.s0.t = ((22079380581 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S04_0501.s0]
  have e1 : RH1E6S04_0501.sL.t = ((22084182824 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S04_0501.sL]
  rw [e0, e1] at h
  exact h

theorem part_062_2 : RS5.BandZeros ((22074587695 : ℝ) / 65536) ((22084182824 : ℝ) / 65536) 254 := by
  have g0 := band_0500
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0501
  exact g1

end RH1E6S04
open RH1E6S04 in
theorem solution : RS5.BandZeros ((22074587695 : ℝ) / 65536) ((22084182824 : ℝ) / 65536) 254 := by
  apply RH1E6S04.part_062_2 <;> assumption
