-- Prove2me | solution 1 for RH1E6S07.part_057_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T01:39:42.150171+00:00
-- url     : https://prove2.me/submissions/de7176da-be49-4a6f-b242-2868e1ac67a3

import Definitions.hex_40.hex_64.Def_RH1E6S07_D057_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S07

theorem band_0462 : RS5.BandZeros ((31645540968 : ℝ) / 65536) ((31650195600 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S07_0462.s0 RH1E6S07_0462.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S07_0462.s0 RH1E6S07_0462.rest = RH1E6S07_0462.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S07_0462.s0 :: RH1E6S07_0462.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S07_0462.s0.t = ((31645540968 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S07_0462.s0]
  have e1 : RH1E6S07_0462.sL.t = ((31650195600 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S07_0462.sL]
  rw [e0, e1] at h
  exact h

theorem band_0463 : RS5.BandZeros ((31650195600 : ℝ) / 65536) ((31654844142 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S07_0463.s0 RH1E6S07_0463.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S07_0463.s0 RH1E6S07_0463.rest = RH1E6S07_0463.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S07_0463.s0 :: RH1E6S07_0463.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S07_0463.s0.t = ((31650195600 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S07_0463.s0]
  have e1 : RH1E6S07_0463.sL.t = ((31654844142 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S07_0463.sL]
  rw [e0, e1] at h
  exact h

theorem part_057_3 : RS5.BandZeros ((31645540968 : ℝ) / 65536) ((31654844142 : ℝ) / 65536) 254 := by
  have g0 := band_0462
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0463
  exact g1

end RH1E6S07
open RH1E6S07 in
theorem solution : RS5.BandZeros ((31645540968 : ℝ) / 65536) ((31654844142 : ℝ) / 65536) 254 := by
  apply RH1E6S07.part_057_3 <;> assumption
