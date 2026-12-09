-- Prove2me | solution 1 for RH1E6S06.part_043_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T19:06:59.840172+00:00
-- url     : https://prove2.me/submissions/866e3e0b-a741-4fec-9fbc-9f0bde3e1b2a

import Definitions.hex_99.hex_a5.Def_RH1E6S06_D043_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S06

theorem band_0350 : RS5.BandZeros ((27864513641 : ℝ) / 65536) ((27869206164 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S06_0350.s0 RH1E6S06_0350.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S06_0350.s0 RH1E6S06_0350.rest = RH1E6S06_0350.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S06_0350.s0 :: RH1E6S06_0350.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S06_0350.s0.t = ((27864513641 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0350.s0]
  have e1 : RH1E6S06_0350.sL.t = ((27869206164 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0350.sL]
  rw [e0, e1] at h
  exact h

theorem band_0351 : RS5.BandZeros ((27869206164 : ℝ) / 65536) ((27873920868 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S06_0351.s0 RH1E6S06_0351.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S06_0351.s0 RH1E6S06_0351.rest = RH1E6S06_0351.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S06_0351.s0 :: RH1E6S06_0351.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S06_0351.s0.t = ((27869206164 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0351.s0]
  have e1 : RH1E6S06_0351.sL.t = ((27873920868 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0351.sL]
  rw [e0, e1] at h
  exact h

theorem part_043_3 : RS5.BandZeros ((27864513641 : ℝ) / 65536) ((27873920868 : ℝ) / 65536) 254 := by
  have g0 := band_0350
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0351
  exact g1

end RH1E6S06
open RH1E6S06 in
theorem solution : RS5.BandZeros ((27864513641 : ℝ) / 65536) ((27873920868 : ℝ) / 65536) 254 := by
  apply RH1E6S06.part_043_3 <;> assumption
