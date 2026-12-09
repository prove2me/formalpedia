-- Prove2me | solution 1 for RH1E6S01.part_019_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T00:00:59.419528+00:00
-- url     : https://prove2.me/submissions/1d13f601-ad4d-41de-bb31-23a866124fcd

import Definitions.hex_50.hex_1f.Def_RH1E6S01_D019_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S01

theorem band_0156 : RS5.BandZeros ((10636493123 : ℝ) / 65536) ((10641640528 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S01_0156.s0 RH1E6S01_0156.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S01_0156.s0 RH1E6S01_0156.rest = RH1E6S01_0156.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S01_0156.s0 :: RH1E6S01_0156.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S01_0156.s0.t = ((10636493123 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S01_0156.s0]
  have e1 : RH1E6S01_0156.sL.t = ((10641640528 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S01_0156.sL]
  rw [e0, e1] at h
  exact h

theorem band_0157 : RS5.BandZeros ((10641640528 : ℝ) / 65536) ((10646777556 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S01_0157.s0 RH1E6S01_0157.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S01_0157.s0 RH1E6S01_0157.rest = RH1E6S01_0157.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S01_0157.s0 :: RH1E6S01_0157.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S01_0157.s0.t = ((10641640528 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S01_0157.s0]
  have e1 : RH1E6S01_0157.sL.t = ((10646777556 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S01_0157.sL]
  rw [e0, e1] at h
  exact h

theorem part_019_2 : RS5.BandZeros ((10636493123 : ℝ) / 65536) ((10646777556 : ℝ) / 65536) 254 := by
  have g0 := band_0156
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0157
  exact g1

end RH1E6S01
open RH1E6S01 in
theorem solution : RS5.BandZeros ((10636493123 : ℝ) / 65536) ((10646777556 : ℝ) / 65536) 254 := by
  apply RH1E6S01.part_019_2 <;> assumption
