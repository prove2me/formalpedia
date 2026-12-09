-- Prove2me | solution 1 for RH1E6S10.part_076_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T02:24:20.627416+00:00
-- url     : https://prove2.me/submissions/0f9e6ac7-2ef0-4250-9435-8a1431a69c82

import Definitions.hex_50.hex_66.Def_RH1E6S10_D076_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S10

theorem band_0612 : RS5.BandZeros ((42104302213 : ℝ) / 65536) ((42108853596 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S10_0612.s0 RH1E6S10_0612.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S10_0612.s0 RH1E6S10_0612.rest = RH1E6S10_0612.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S10_0612.s0 :: RH1E6S10_0612.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S10_0612.s0.t = ((42104302213 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0612.s0]
  have e1 : RH1E6S10_0612.sL.t = ((42108853596 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0612.sL]
  rw [e0, e1] at h
  exact h

theorem band_0613 : RS5.BandZeros ((42108853596 : ℝ) / 65536) ((42113378165 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S10_0613.s0 RH1E6S10_0613.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S10_0613.s0 RH1E6S10_0613.rest = RH1E6S10_0613.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S10_0613.s0 :: RH1E6S10_0613.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S10_0613.s0.t = ((42108853596 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0613.s0]
  have e1 : RH1E6S10_0613.sL.t = ((42113378165 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S10_0613.sL]
  rw [e0, e1] at h
  exact h

theorem part_076_2 : RS5.BandZeros ((42104302213 : ℝ) / 65536) ((42113378165 : ℝ) / 65536) 254 := by
  have g0 := band_0612
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0613
  exact g1

end RH1E6S10
open RH1E6S10 in
theorem solution : RS5.BandZeros ((42104302213 : ℝ) / 65536) ((42113378165 : ℝ) / 65536) 254 := by
  apply RH1E6S10.part_076_2 <;> assumption
