-- Prove2me | solution 1 for RH1E6S11.part_057_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T05:41:51.155573+00:00
-- url     : https://prove2.me/submissions/72401522-b0db-4b81-8980-83eb800dca40

import Definitions.hex_8e.hex_c4.Def_RH1E6S11_D057_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S11

theorem band_0456 : RS5.BandZeros ((44659351155 : ℝ) / 65536) ((44663861655 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S11_0456.s0 RH1E6S11_0456.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S11_0456.s0 RH1E6S11_0456.rest = RH1E6S11_0456.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S11_0456.s0 :: RH1E6S11_0456.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S11_0456.s0.t = ((44659351155 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S11_0456.s0]
  have e1 : RH1E6S11_0456.sL.t = ((44663861655 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S11_0456.sL]
  rw [e0, e1] at h
  exact h

theorem band_0457 : RS5.BandZeros ((44663861655 : ℝ) / 65536) ((44668380994 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S11_0457.s0 RH1E6S11_0457.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S11_0457.s0 RH1E6S11_0457.rest = RH1E6S11_0457.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S11_0457.s0 :: RH1E6S11_0457.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S11_0457.s0.t = ((44663861655 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S11_0457.s0]
  have e1 : RH1E6S11_0457.sL.t = ((44668380994 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S11_0457.sL]
  rw [e0, e1] at h
  exact h

theorem part_057_0 : RS5.BandZeros ((44659351155 : ℝ) / 65536) ((44668380994 : ℝ) / 65536) 254 := by
  have g0 := band_0456
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0457
  exact g1

end RH1E6S11
open RH1E6S11 in
theorem solution : RS5.BandZeros ((44659351155 : ℝ) / 65536) ((44668380994 : ℝ) / 65536) 254 := by
  apply RH1E6S11.part_057_0 <;> assumption
