-- Prove2me | solution 1 for RH1E6S13.part_013_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T19:30:39.626233+00:00
-- url     : https://prove2.me/submissions/d166eb02-15af-42ce-adbc-16dd4dfcf557

import Definitions.hex_bd.hex_75.Def_RH1E6S13_D013_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S13

theorem band_0104 : RS5.BandZeros ((49617074697 : ℝ) / 65536) ((49621509418 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S13_0104.s0 RH1E6S13_0104.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S13_0104.s0 RH1E6S13_0104.rest = RH1E6S13_0104.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S13_0104.s0 :: RH1E6S13_0104.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S13_0104.s0.t = ((49617074697 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0104.s0]
  have e1 : RH1E6S13_0104.sL.t = ((49621509418 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0104.sL]
  rw [e0, e1] at h
  exact h

theorem band_0105 : RS5.BandZeros ((49621509418 : ℝ) / 65536) ((49626005697 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S13_0105.s0 RH1E6S13_0105.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S13_0105.s0 RH1E6S13_0105.rest = RH1E6S13_0105.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S13_0105.s0 :: RH1E6S13_0105.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S13_0105.s0.t = ((49621509418 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0105.s0]
  have e1 : RH1E6S13_0105.sL.t = ((49626005697 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0105.sL]
  rw [e0, e1] at h
  exact h

theorem part_013_0 : RS5.BandZeros ((49617074697 : ℝ) / 65536) ((49626005697 : ℝ) / 65536) 254 := by
  have g0 := band_0104
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0105
  exact g1

end RH1E6S13
open RH1E6S13 in
theorem solution : RS5.BandZeros ((49617074697 : ℝ) / 65536) ((49626005697 : ℝ) / 65536) 254 := by
  apply RH1E6S13.part_013_0 <;> assumption
