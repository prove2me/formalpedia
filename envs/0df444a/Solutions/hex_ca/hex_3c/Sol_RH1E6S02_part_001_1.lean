-- Prove2me | solution 1 for RH1E6S02.part_001_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T02:10:36.344568+00:00
-- url     : https://prove2.me/submissions/373020de-6ef1-4eb9-9307-829c88b3659c

import Definitions.hex_a3.hex_b1.Def_RH1E6S02_D001_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S02

theorem band_0010 : RS5.BandZeros ((13157641508 : ℝ) / 65536) ((13162668753 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S02_0010.s0 RH1E6S02_0010.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S02_0010.s0 RH1E6S02_0010.rest = RH1E6S02_0010.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S02_0010.s0 :: RH1E6S02_0010.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S02_0010.s0.t = ((13157641508 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S02_0010.s0]
  have e1 : RH1E6S02_0010.sL.t = ((13162668753 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S02_0010.sL]
  rw [e0, e1] at h
  exact h

theorem band_0011 : RS5.BandZeros ((13162668753 : ℝ) / 65536) ((13167725277 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S02_0011.s0 RH1E6S02_0011.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S02_0011.s0 RH1E6S02_0011.rest = RH1E6S02_0011.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S02_0011.s0 :: RH1E6S02_0011.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S02_0011.s0.t = ((13162668753 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S02_0011.s0]
  have e1 : RH1E6S02_0011.sL.t = ((13167725277 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S02_0011.sL]
  rw [e0, e1] at h
  exact h

theorem part_001_1 : RS5.BandZeros ((13157641508 : ℝ) / 65536) ((13167725277 : ℝ) / 65536) 254 := by
  have g0 := band_0010
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0011
  exact g1

end RH1E6S02
open RH1E6S02 in
theorem solution : RS5.BandZeros ((13157641508 : ℝ) / 65536) ((13167725277 : ℝ) / 65536) 254 := by
  apply RH1E6S02.part_001_1 <;> assumption
