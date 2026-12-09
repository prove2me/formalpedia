-- Prove2me | solution 1 for RH1E6S03.part_079_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T08:11:15.459889+00:00
-- url     : https://prove2.me/submissions/06c362cb-609b-42c8-b472-bd0c5a30c256

import Definitions.hex_bf.hex_68.Def_RH1E6S03_D079_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S03

theorem band_0632 : RS5.BandZeros ((19478522305 : ℝ) / 65536) ((19483380454 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S03_0632.s0 RH1E6S03_0632.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S03_0632.s0 RH1E6S03_0632.rest = RH1E6S03_0632.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S03_0632.s0 :: RH1E6S03_0632.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S03_0632.s0.t = ((19478522305 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S03_0632.s0]
  have e1 : RH1E6S03_0632.sL.t = ((19483380454 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S03_0632.sL]
  rw [e0, e1] at h
  exact h

theorem band_0633 : RS5.BandZeros ((19483380454 : ℝ) / 65536) ((19488238491 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S03_0633.s0 RH1E6S03_0633.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S03_0633.s0 RH1E6S03_0633.rest = RH1E6S03_0633.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S03_0633.s0 :: RH1E6S03_0633.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S03_0633.s0.t = ((19483380454 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S03_0633.s0]
  have e1 : RH1E6S03_0633.sL.t = ((19488238491 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S03_0633.sL]
  rw [e0, e1] at h
  exact h

theorem part_079_0 : RS5.BandZeros ((19478522305 : ℝ) / 65536) ((19488238491 : ℝ) / 65536) 254 := by
  have g0 := band_0632
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0633
  exact g1

end RH1E6S03
open RH1E6S03 in
theorem solution : RS5.BandZeros ((19478522305 : ℝ) / 65536) ((19488238491 : ℝ) / 65536) 254 := by
  apply RH1E6S03.part_079_0 <;> assumption
