-- Prove2me | solution 1 for RH1E6S03.part_029_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T06:20:27.247864+00:00
-- url     : https://prove2.me/submissions/b82041ec-3854-4e67-893d-ebcf8d3cdca1

import Definitions.hex_60.hex_9b.Def_RH1E6S03_D029_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S03

theorem band_0236 : RS5.BandZeros ((17545471105 : ℝ) / 65536) ((17550376880 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S03_0236.s0 RH1E6S03_0236.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S03_0236.s0 RH1E6S03_0236.rest = RH1E6S03_0236.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S03_0236.s0 :: RH1E6S03_0236.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S03_0236.s0.t = ((17545471105 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S03_0236.s0]
  have e1 : RH1E6S03_0236.sL.t = ((17550376880 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S03_0236.sL]
  rw [e0, e1] at h
  exact h

theorem band_0237 : RS5.BandZeros ((17550376880 : ℝ) / 65536) ((17555282525 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S03_0237.s0 RH1E6S03_0237.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S03_0237.s0 RH1E6S03_0237.rest = RH1E6S03_0237.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S03_0237.s0 :: RH1E6S03_0237.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S03_0237.s0.t = ((17550376880 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S03_0237.s0]
  have e1 : RH1E6S03_0237.sL.t = ((17555282525 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S03_0237.sL]
  rw [e0, e1] at h
  exact h

theorem part_029_2 : RS5.BandZeros ((17545471105 : ℝ) / 65536) ((17555282525 : ℝ) / 65536) 254 := by
  have g0 := band_0236
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0237
  exact g1

end RH1E6S03
open RH1E6S03 in
theorem solution : RS5.BandZeros ((17545471105 : ℝ) / 65536) ((17555282525 : ℝ) / 65536) 254 := by
  apply RH1E6S03.part_029_2 <;> assumption
