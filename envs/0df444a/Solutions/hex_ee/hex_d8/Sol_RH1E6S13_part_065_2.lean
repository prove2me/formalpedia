-- Prove2me | solution 1 for RH1E6S13.part_065_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T00:44:54.876659+00:00
-- url     : https://prove2.me/submissions/4c507d84-3565-45d1-babc-33e7681a03a9

import Definitions.hex_b8.hex_b7.Def_RH1E6S13_D065_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S13

theorem band_0524 : RS5.BandZeros ((51491449326 : ℝ) / 65536) ((51495887579 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S13_0524.s0 RH1E6S13_0524.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S13_0524.s0 RH1E6S13_0524.rest = RH1E6S13_0524.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S13_0524.s0 :: RH1E6S13_0524.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S13_0524.s0.t = ((51491449326 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0524.s0]
  have e1 : RH1E6S13_0524.sL.t = ((51495887579 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0524.sL]
  rw [e0, e1] at h
  exact h

theorem band_0525 : RS5.BandZeros ((51495887579 : ℝ) / 65536) ((51500360883 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S13_0525.s0 RH1E6S13_0525.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S13_0525.s0 RH1E6S13_0525.rest = RH1E6S13_0525.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S13_0525.s0 :: RH1E6S13_0525.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S13_0525.s0.t = ((51495887579 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0525.s0]
  have e1 : RH1E6S13_0525.sL.t = ((51500360883 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0525.sL]
  rw [e0, e1] at h
  exact h

theorem part_065_2 : RS5.BandZeros ((51491449326 : ℝ) / 65536) ((51500360883 : ℝ) / 65536) 254 := by
  have g0 := band_0524
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0525
  exact g1

end RH1E6S13
open RH1E6S13 in
theorem solution : RS5.BandZeros ((51491449326 : ℝ) / 65536) ((51500360883 : ℝ) / 65536) 254 := by
  apply RH1E6S13.part_065_2 <;> assumption
