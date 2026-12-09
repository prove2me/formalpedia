-- Prove2me | solution 1 for RH1E6S11.part_037_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T04:47:57.605356+00:00
-- url     : https://prove2.me/submissions/cf191127-c871-400d-ada0-506695c497f6

import Definitions.hex_2b.hex_dd.Def_RH1E6S11_D037_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S11

theorem band_0302 : RS5.BandZeros ((43964262154 : ℝ) / 65536) ((43968787655 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S11_0302.s0 RH1E6S11_0302.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S11_0302.s0 RH1E6S11_0302.rest = RH1E6S11_0302.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S11_0302.s0 :: RH1E6S11_0302.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S11_0302.s0.t = ((43964262154 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S11_0302.s0]
  have e1 : RH1E6S11_0302.sL.t = ((43968787655 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S11_0302.sL]
  rw [e0, e1] at h
  exact h

theorem band_0303 : RS5.BandZeros ((43968787655 : ℝ) / 65536) ((43973304225 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S11_0303.s0 RH1E6S11_0303.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S11_0303.s0 RH1E6S11_0303.rest = RH1E6S11_0303.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S11_0303.s0 :: RH1E6S11_0303.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S11_0303.s0.t = ((43968787655 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S11_0303.s0]
  have e1 : RH1E6S11_0303.sL.t = ((43973304225 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S11_0303.sL]
  rw [e0, e1] at h
  exact h

theorem part_037_3 : RS5.BandZeros ((43964262154 : ℝ) / 65536) ((43973304225 : ℝ) / 65536) 254 := by
  have g0 := band_0302
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0303
  exact g1

end RH1E6S11
open RH1E6S11 in
theorem solution : RS5.BandZeros ((43964262154 : ℝ) / 65536) ((43973304225 : ℝ) / 65536) 254 := by
  apply RH1E6S11.part_037_3 <;> assumption
