-- Prove2me | solution 1 for RH1E6S14.part_033_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T04:29:06.328461+00:00
-- url     : https://prove2.me/submissions/d87f872c-46f6-4fc7-bad7-dfed23d16d7d

import Definitions.hex_60.hex_6e.Def_RH1E6S14_D033_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S14

theorem band_0268 : RS5.BandZeros ((53619979658 : ℝ) / 65536) ((53624413182 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S14_0268.s0 RH1E6S14_0268.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S14_0268.s0 RH1E6S14_0268.rest = RH1E6S14_0268.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S14_0268.s0 :: RH1E6S14_0268.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S14_0268.s0.t = ((53619979658 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0268.s0]
  have e1 : RH1E6S14_0268.sL.t = ((53624413182 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0268.sL]
  rw [e0, e1] at h
  exact h

theorem band_0269 : RS5.BandZeros ((53624413182 : ℝ) / 65536) ((53628863772 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S14_0269.s0 RH1E6S14_0269.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S14_0269.s0 RH1E6S14_0269.rest = RH1E6S14_0269.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S14_0269.s0 :: RH1E6S14_0269.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S14_0269.s0.t = ((53624413182 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0269.s0]
  have e1 : RH1E6S14_0269.sL.t = ((53628863772 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S14_0269.sL]
  rw [e0, e1] at h
  exact h

theorem part_033_2 : RS5.BandZeros ((53619979658 : ℝ) / 65536) ((53628863772 : ℝ) / 65536) 254 := by
  have g0 := band_0268
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0269
  exact g1

end RH1E6S14
open RH1E6S14 in
theorem solution : RS5.BandZeros ((53619979658 : ℝ) / 65536) ((53628863772 : ℝ) / 65536) 254 := by
  apply RH1E6S14.part_033_2 <;> assumption
