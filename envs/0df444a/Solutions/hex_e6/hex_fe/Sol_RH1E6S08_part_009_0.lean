-- Prove2me | solution 1 for RH1E6S08.part_009_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T04:20:21.303059+00:00
-- url     : https://prove2.me/submissions/9046ab4c-c34b-460d-814c-1319129d4a18

import Definitions.hex_a6.hex_8d.Def_RH1E6S08_D009_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S08

theorem band_0072 : RS5.BandZeros ((33101529366 : ℝ) / 65536) ((33106173750 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S08_0072.s0 RH1E6S08_0072.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S08_0072.s0 RH1E6S08_0072.rest = RH1E6S08_0072.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S08_0072.s0 :: RH1E6S08_0072.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S08_0072.s0.t = ((33101529366 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0072.s0]
  have e1 : RH1E6S08_0072.sL.t = ((33106173750 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0072.sL]
  rw [e0, e1] at h
  exact h

theorem band_0073 : RS5.BandZeros ((33106173750 : ℝ) / 65536) ((33110794669 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S08_0073.s0 RH1E6S08_0073.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S08_0073.s0 RH1E6S08_0073.rest = RH1E6S08_0073.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S08_0073.s0 :: RH1E6S08_0073.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S08_0073.s0.t = ((33106173750 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0073.s0]
  have e1 : RH1E6S08_0073.sL.t = ((33110794669 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0073.sL]
  rw [e0, e1] at h
  exact h

theorem part_009_0 : RS5.BandZeros ((33101529366 : ℝ) / 65536) ((33110794669 : ℝ) / 65536) 254 := by
  have g0 := band_0072
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0073
  exact g1

end RH1E6S08
open RH1E6S08 in
theorem solution : RS5.BandZeros ((33101529366 : ℝ) / 65536) ((33110794669 : ℝ) / 65536) 254 := by
  apply RH1E6S08.part_009_0 <;> assumption
