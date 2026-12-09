-- Prove2me | solution 1 for RH1E6S16.part_040_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T16:24:42.72288+00:00
-- url     : https://prove2.me/submissions/e19e2161-467f-4acc-9446-1078afc12855

import Definitions.hex_a3.hex_04.Def_RH1E6S16_D040_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S16

theorem band_0322 : RS5.BandZeros ((60399334214 : ℝ) / 65536) ((60403721591 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S16_0322.s0 RH1E6S16_0322.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S16_0322.s0 RH1E6S16_0322.rest = RH1E6S16_0322.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S16_0322.s0 :: RH1E6S16_0322.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S16_0322.s0.t = ((60399334214 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0322.s0]
  have e1 : RH1E6S16_0322.sL.t = ((60403721591 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0322.sL]
  rw [e0, e1] at h
  exact h

theorem band_0323 : RS5.BandZeros ((60403721591 : ℝ) / 65536) ((60408112301 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S16_0323.s0 RH1E6S16_0323.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S16_0323.s0 RH1E6S16_0323.rest = RH1E6S16_0323.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S16_0323.s0 :: RH1E6S16_0323.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S16_0323.s0.t = ((60403721591 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0323.s0]
  have e1 : RH1E6S16_0323.sL.t = ((60408112301 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0323.sL]
  rw [e0, e1] at h
  exact h

theorem part_040_1 : RS5.BandZeros ((60399334214 : ℝ) / 65536) ((60408112301 : ℝ) / 65536) 254 := by
  have g0 := band_0322
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0323
  exact g1

end RH1E6S16
open RH1E6S16 in
theorem solution : RS5.BandZeros ((60399334214 : ℝ) / 65536) ((60408112301 : ℝ) / 65536) 254 := by
  apply RH1E6S16.part_040_1 <;> assumption
