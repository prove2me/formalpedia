-- Prove2me | solution 1 for RH1E6S12.part_057_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T10:14:10.001809+00:00
-- url     : https://prove2.me/submissions/cb75dec8-35ff-4cfe-9533-b677cee72ac7

import Definitions.hex_fb.hex_f2.Def_RH1E6S12_D057_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S12

theorem band_0462 : RS5.BandZeros ((47950280016 : ℝ) / 65536) ((47954765683 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S12_0462.s0 RH1E6S12_0462.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S12_0462.s0 RH1E6S12_0462.rest = RH1E6S12_0462.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S12_0462.s0 :: RH1E6S12_0462.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S12_0462.s0.t = ((47950280016 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S12_0462.s0]
  have e1 : RH1E6S12_0462.sL.t = ((47954765683 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S12_0462.sL]
  rw [e0, e1] at h
  exact h

theorem band_0463 : RS5.BandZeros ((47954765683 : ℝ) / 65536) ((47959240399 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S12_0463.s0 RH1E6S12_0463.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S12_0463.s0 RH1E6S12_0463.rest = RH1E6S12_0463.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S12_0463.s0 :: RH1E6S12_0463.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S12_0463.s0.t = ((47954765683 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S12_0463.s0]
  have e1 : RH1E6S12_0463.sL.t = ((47959240399 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S12_0463.sL]
  rw [e0, e1] at h
  exact h

theorem part_057_3 : RS5.BandZeros ((47950280016 : ℝ) / 65536) ((47959240399 : ℝ) / 65536) 254 := by
  have g0 := band_0462
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0463
  exact g1

end RH1E6S12
open RH1E6S12 in
theorem solution : RS5.BandZeros ((47950280016 : ℝ) / 65536) ((47959240399 : ℝ) / 65536) 254 := by
  apply RH1E6S12.part_057_3 <;> assumption
