-- Prove2me | solution 1 for RH1E6S16.part_084_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T19:02:54.936653+00:00
-- url     : https://prove2.me/submissions/aeb120ff-d07e-444a-8e84-cab0470d3471

import Definitions.hex_83.hex_a2.Def_RH1E6S16_D084_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S16

theorem band_0674 : RS5.BandZeros ((61945084694 : ℝ) / 65536) ((61949461260 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S16_0674.s0 RH1E6S16_0674.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S16_0674.s0 RH1E6S16_0674.rest = RH1E6S16_0674.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S16_0674.s0 :: RH1E6S16_0674.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S16_0674.s0.t = ((61945084694 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0674.s0]
  have e1 : RH1E6S16_0674.sL.t = ((61949461260 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0674.sL]
  rw [e0, e1] at h
  exact h

theorem band_0675 : RS5.BandZeros ((61949461260 : ℝ) / 65536) ((61953853872 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S16_0675.s0 RH1E6S16_0675.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S16_0675.s0 RH1E6S16_0675.rest = RH1E6S16_0675.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S16_0675.s0 :: RH1E6S16_0675.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S16_0675.s0.t = ((61949461260 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0675.s0]
  have e1 : RH1E6S16_0675.sL.t = ((61953853872 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S16_0675.sL]
  rw [e0, e1] at h
  exact h

theorem part_084_1 : RS5.BandZeros ((61945084694 : ℝ) / 65536) ((61953853872 : ℝ) / 65536) 254 := by
  have g0 := band_0674
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0675
  exact g1

end RH1E6S16
open RH1E6S16 in
theorem solution : RS5.BandZeros ((61945084694 : ℝ) / 65536) ((61953853872 : ℝ) / 65536) 254 := by
  apply RH1E6S16.part_084_1 <;> assumption
