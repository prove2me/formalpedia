-- Prove2me | solution 1 for RH1E6S01.part_055_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T01:16:30.341769+00:00
-- url     : https://prove2.me/submissions/dab3aefa-ffb1-4fe9-9b24-d9bd5b2f6fe7

import Definitions.hex_4f.hex_05.Def_RH1E6S01_D055_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S01

theorem band_0444 : RS5.BandZeros ((12109356818 : ℝ) / 65536) ((12114459370 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S01_0444.s0 RH1E6S01_0444.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S01_0444.s0 RH1E6S01_0444.rest = RH1E6S01_0444.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S01_0444.s0 :: RH1E6S01_0444.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S01_0444.s0.t = ((12109356818 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S01_0444.s0]
  have e1 : RH1E6S01_0444.sL.t = ((12114459370 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S01_0444.sL]
  rw [e0, e1] at h
  exact h

theorem band_0445 : RS5.BandZeros ((12114459370 : ℝ) / 65536) ((12119531699 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S01_0445.s0 RH1E6S01_0445.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S01_0445.s0 RH1E6S01_0445.rest = RH1E6S01_0445.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S01_0445.s0 :: RH1E6S01_0445.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S01_0445.s0.t = ((12114459370 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S01_0445.s0]
  have e1 : RH1E6S01_0445.sL.t = ((12119531699 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S01_0445.sL]
  rw [e0, e1] at h
  exact h

theorem part_055_2 : RS5.BandZeros ((12109356818 : ℝ) / 65536) ((12119531699 : ℝ) / 65536) 254 := by
  have g0 := band_0444
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0445
  exact g1

end RH1E6S01
open RH1E6S01 in
theorem solution : RS5.BandZeros ((12109356818 : ℝ) / 65536) ((12119531699 : ℝ) / 65536) 254 := by
  apply RH1E6S01.part_055_2 <;> assumption
