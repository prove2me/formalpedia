-- Prove2me | solution 1 for RH1E6S14.part_068_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T06:22:43.455647+00:00
-- url     : https://prove2.me/submissions/88ec946c-e1e1-4264-8532-28982e5ecfed

import Definitions.hex_1a.hex_7a.Def_RH1E6S14_D068_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S14

theorem band_0546 : RS5.BandZeros ((54853248520 : ℝ) / 65536) ((54857660522 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S14_0546.s0 RH1E6S14_0546.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S14_0546.s0 RH1E6S14_0546.rest = RH1E6S14_0546.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S14_0546.s0 :: RH1E6S14_0546.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S14_0546.s0.t = ((54853248520 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0546.s0]
  have e1 : RH1E6S14_0546.sL.t = ((54857660522 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0546.sL]
  rw [e0, e1] at h
  exact h

theorem band_0547 : RS5.BandZeros ((54857660522 : ℝ) / 65536) ((54862105208 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S14_0547.s0 RH1E6S14_0547.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S14_0547.s0 RH1E6S14_0547.rest = RH1E6S14_0547.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S14_0547.s0 :: RH1E6S14_0547.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S14_0547.s0.t = ((54857660522 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0547.s0]
  have e1 : RH1E6S14_0547.sL.t = ((54862105208 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0547.sL]
  rw [e0, e1] at h
  exact h

theorem part_068_1 : RS5.BandZeros ((54853248520 : ℝ) / 65536) ((54862105208 : ℝ) / 65536) 254 := by
  have g0 := band_0546
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0547
  exact g1

end RH1E6S14
open RH1E6S14 in
theorem solution : RS5.BandZeros ((54853248520 : ℝ) / 65536) ((54862105208 : ℝ) / 65536) 254 := by
  apply RH1E6S14.part_068_1 <;> assumption
