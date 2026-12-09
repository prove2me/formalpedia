-- Prove2me | solution 1 for RH1E6S11.part_020_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T03:57:10.539565+00:00
-- url     : https://prove2.me/submissions/3c272d8b-c981-4fee-b380-bfd788904a39

import Definitions.hex_a2.hex_e6.Def_RH1E6S11_D020_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S11

theorem band_0160 : RS5.BandZeros ((43322502992 : ℝ) / 65536) ((43327043150 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S11_0160.s0 RH1E6S11_0160.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S11_0160.s0 RH1E6S11_0160.rest = RH1E6S11_0160.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S11_0160.s0 :: RH1E6S11_0160.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S11_0160.s0.t = ((43322502992 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S11_0160.s0]
  have e1 : RH1E6S11_0160.sL.t = ((43327043150 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S11_0160.sL]
  rw [e0, e1] at h
  exact h

theorem band_0161 : RS5.BandZeros ((43327043150 : ℝ) / 65536) ((43331547658 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S11_0161.s0 RH1E6S11_0161.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S11_0161.s0 RH1E6S11_0161.rest = RH1E6S11_0161.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S11_0161.s0 :: RH1E6S11_0161.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S11_0161.s0.t = ((43327043150 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S11_0161.s0]
  have e1 : RH1E6S11_0161.sL.t = ((43331547658 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S11_0161.sL]
  rw [e0, e1] at h
  exact h

theorem part_020_0 : RS5.BandZeros ((43322502992 : ℝ) / 65536) ((43331547658 : ℝ) / 65536) 254 := by
  have g0 := band_0160
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0161
  exact g1

end RH1E6S11
open RH1E6S11 in
theorem solution : RS5.BandZeros ((43322502992 : ℝ) / 65536) ((43331547658 : ℝ) / 65536) 254 := by
  apply RH1E6S11.part_020_0 <;> assumption
