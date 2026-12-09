-- Prove2me | solution 1 for RH1E6S14.part_042_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T05:02:00.860443+00:00
-- url     : https://prove2.me/submissions/e46f22ee-8bb5-4a23-87db-c32ca65aceea

import Definitions.hex_ad.hex_dc.Def_RH1E6S14_D042_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S14

theorem band_0338 : RS5.BandZeros ((53930731794 : ℝ) / 65536) ((53935158392 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S14_0338.s0 RH1E6S14_0338.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S14_0338.s0 RH1E6S14_0338.rest = RH1E6S14_0338.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S14_0338.s0 :: RH1E6S14_0338.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S14_0338.s0.t = ((53930731794 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0338.s0]
  have e1 : RH1E6S14_0338.sL.t = ((53935158392 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0338.sL]
  rw [e0, e1] at h
  exact h

theorem band_0339 : RS5.BandZeros ((53935158392 : ℝ) / 65536) ((53939617561 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S14_0339.s0 RH1E6S14_0339.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S14_0339.s0 RH1E6S14_0339.rest = RH1E6S14_0339.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S14_0339.s0 :: RH1E6S14_0339.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S14_0339.s0.t = ((53935158392 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0339.s0]
  have e1 : RH1E6S14_0339.sL.t = ((53939617561 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0339.sL]
  rw [e0, e1] at h
  exact h

theorem part_042_1 : RS5.BandZeros ((53930731794 : ℝ) / 65536) ((53939617561 : ℝ) / 65536) 254 := by
  have g0 := band_0338
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0339
  exact g1

end RH1E6S14
open RH1E6S14 in
theorem solution : RS5.BandZeros ((53930731794 : ℝ) / 65536) ((53939617561 : ℝ) / 65536) 254 := by
  apply RH1E6S14.part_042_1 <;> assumption
