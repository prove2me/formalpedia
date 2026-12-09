-- Prove2me | solution 1 for RH1E6S13.part_027_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T21:52:18.234419+00:00
-- url     : https://prove2.me/submissions/5f5ab614-514b-4d4e-87ca-da0ef6f742e8

import Definitions.hex_89.hex_f1.Def_RH1E6S13_D027_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S13

theorem band_0220 : RS5.BandZeros ((50135330067 : ℝ) / 65536) ((50139813600 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S13_0220.s0 RH1E6S13_0220.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S13_0220.s0 RH1E6S13_0220.rest = RH1E6S13_0220.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S13_0220.s0 :: RH1E6S13_0220.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S13_0220.s0.t = ((50135330067 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0220.s0]
  have e1 : RH1E6S13_0220.sL.t = ((50139813600 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0220.sL]
  rw [e0, e1] at h
  exact h

theorem band_0221 : RS5.BandZeros ((50139813600 : ℝ) / 65536) ((50144270725 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S13_0221.s0 RH1E6S13_0221.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S13_0221.s0 RH1E6S13_0221.rest = RH1E6S13_0221.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S13_0221.s0 :: RH1E6S13_0221.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S13_0221.s0.t = ((50139813600 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0221.s0]
  have e1 : RH1E6S13_0221.sL.t = ((50144270725 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0221.sL]
  rw [e0, e1] at h
  exact h

theorem part_027_2 : RS5.BandZeros ((50135330067 : ℝ) / 65536) ((50144270725 : ℝ) / 65536) 254 := by
  have g0 := band_0220
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0221
  exact g1

end RH1E6S13
open RH1E6S13 in
theorem solution : RS5.BandZeros ((50135330067 : ℝ) / 65536) ((50144270725 : ℝ) / 65536) 254 := by
  apply RH1E6S13.part_027_2 <;> assumption
