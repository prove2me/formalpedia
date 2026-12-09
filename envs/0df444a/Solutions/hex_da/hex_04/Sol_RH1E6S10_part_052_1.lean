-- Prove2me | solution 1 for RH1E6S10.part_052_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T01:17:07.920679+00:00
-- url     : https://prove2.me/submissions/888a21ed-a167-4bf9-bdc2-e7fa577c1d52

import Definitions.hex_66.hex_48.Def_RH1E6S10_D052_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S10

theorem band_0418 : RS5.BandZeros ((41223988898 : ℝ) / 65536) ((41228539693 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S10_0418.s0 RH1E6S10_0418.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S10_0418.s0 RH1E6S10_0418.rest = RH1E6S10_0418.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S10_0418.s0 :: RH1E6S10_0418.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S10_0418.s0.t = ((41223988898 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0418.s0]
  have e1 : RH1E6S10_0418.sL.t = ((41228539693 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0418.sL]
  rw [e0, e1] at h
  exact h

theorem band_0419 : RS5.BandZeros ((41228539693 : ℝ) / 65536) ((41233090444 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S10_0419.s0 RH1E6S10_0419.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S10_0419.s0 RH1E6S10_0419.rest = RH1E6S10_0419.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S10_0419.s0 :: RH1E6S10_0419.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S10_0419.s0.t = ((41228539693 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0419.s0]
  have e1 : RH1E6S10_0419.sL.t = ((41233090444 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0419.sL]
  rw [e0, e1] at h
  exact h

theorem part_052_1 : RS5.BandZeros ((41223988898 : ℝ) / 65536) ((41233090444 : ℝ) / 65536) 254 := by
  have g0 := band_0418
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0419
  exact g1

end RH1E6S10
open RH1E6S10 in
theorem solution : RS5.BandZeros ((41223988898 : ℝ) / 65536) ((41233090444 : ℝ) / 65536) 254 := by
  apply RH1E6S10.part_052_1 <;> assumption
