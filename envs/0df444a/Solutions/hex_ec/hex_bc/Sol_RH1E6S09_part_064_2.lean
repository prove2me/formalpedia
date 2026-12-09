-- Prove2me | solution 1 for RH1E6S09.part_064_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T13:44:57.673078+00:00
-- url     : https://prove2.me/submissions/d3a59fe4-d8c8-479c-aed4-b4858a263be1

import Definitions.hex_6b.hex_d1.Def_RH1E6S09_D064_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S09

theorem band_0516 : RS5.BandZeros ((38409368407 : ℝ) / 65536) ((38413932333 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S09_0516.s0 RH1E6S09_0516.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S09_0516.s0 RH1E6S09_0516.rest = RH1E6S09_0516.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S09_0516.s0 :: RH1E6S09_0516.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S09_0516.s0.t = ((38409368407 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0516.s0]
  have e1 : RH1E6S09_0516.sL.t = ((38413932333 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0516.sL]
  rw [e0, e1] at h
  exact h

theorem band_0517 : RS5.BandZeros ((38413932333 : ℝ) / 65536) ((38418512381 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S09_0517.s0 RH1E6S09_0517.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S09_0517.s0 RH1E6S09_0517.rest = RH1E6S09_0517.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S09_0517.s0 :: RH1E6S09_0517.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S09_0517.s0.t = ((38413932333 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0517.s0]
  have e1 : RH1E6S09_0517.sL.t = ((38418512381 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0517.sL]
  rw [e0, e1] at h
  exact h

theorem part_064_2 : RS5.BandZeros ((38409368407 : ℝ) / 65536) ((38418512381 : ℝ) / 65536) 254 := by
  have g0 := band_0516
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0517
  exact g1

end RH1E6S09
open RH1E6S09 in
theorem solution : RS5.BandZeros ((38409368407 : ℝ) / 65536) ((38418512381 : ℝ) / 65536) 254 := by
  apply RH1E6S09.part_064_2 <;> assumption
