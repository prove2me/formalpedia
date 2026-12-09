-- Prove2me | solution 1 for RH1E6S12.part_085_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T17:27:39.345305+00:00
-- url     : https://prove2.me/submissions/66814f02-d2f5-41c3-87d3-030831c54ac2

import Definitions.hex_69.hex_e9.Def_RH1E6S12_D085_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S12

theorem band_0680 : RS5.BandZeros ((48926752678 : ℝ) / 65536) ((48931201525 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S12_0680.s0 RH1E6S12_0680.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S12_0680.s0 RH1E6S12_0680.rest = RH1E6S12_0680.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S12_0680.s0 :: RH1E6S12_0680.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S12_0680.s0.t = ((48926752678 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S12_0680.s0]
  have e1 : RH1E6S12_0680.sL.t = ((48931201525 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S12_0680.sL]
  rw [e0, e1] at h
  exact h

theorem band_0681 : RS5.BandZeros ((48931201525 : ℝ) / 65536) ((48935694385 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S12_0681.s0 RH1E6S12_0681.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S12_0681.s0 RH1E6S12_0681.rest = RH1E6S12_0681.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S12_0681.s0 :: RH1E6S12_0681.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S12_0681.s0.t = ((48931201525 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S12_0681.s0]
  have e1 : RH1E6S12_0681.sL.t = ((48935694385 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S12_0681.sL]
  rw [e0, e1] at h
  exact h

theorem part_085_0 : RS5.BandZeros ((48926752678 : ℝ) / 65536) ((48935694385 : ℝ) / 65536) 254 := by
  have g0 := band_0680
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0681
  exact g1

end RH1E6S12
open RH1E6S12 in
theorem solution : RS5.BandZeros ((48926752678 : ℝ) / 65536) ((48935694385 : ℝ) / 65536) 254 := by
  apply RH1E6S12.part_085_0 <;> assumption
