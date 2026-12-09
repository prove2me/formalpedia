-- Prove2me | solution 1 for RH1E6S06.part_040_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T18:55:09.879578+00:00
-- url     : https://prove2.me/submissions/6a9383f8-31b6-4324-a425-19379604078e

import Definitions.hex_96.hex_0a.Def_RH1E6S06_D040_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S06

theorem band_0320 : RS5.BandZeros ((27723441081 : ℝ) / 65536) ((27728147003 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S06_0320.s0 RH1E6S06_0320.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S06_0320.s0 RH1E6S06_0320.rest = RH1E6S06_0320.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S06_0320.s0 :: RH1E6S06_0320.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S06_0320.s0.t = ((27723441081 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0320.s0]
  have e1 : RH1E6S06_0320.sL.t = ((27728147003 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0320.sL]
  rw [e0, e1] at h
  exact h

theorem band_0321 : RS5.BandZeros ((27728147003 : ℝ) / 65536) ((27732859415 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S06_0321.s0 RH1E6S06_0321.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S06_0321.s0 RH1E6S06_0321.rest = RH1E6S06_0321.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S06_0321.s0 :: RH1E6S06_0321.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S06_0321.s0.t = ((27728147003 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0321.s0]
  have e1 : RH1E6S06_0321.sL.t = ((27732859415 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0321.sL]
  rw [e0, e1] at h
  exact h

theorem part_040_0 : RS5.BandZeros ((27723441081 : ℝ) / 65536) ((27732859415 : ℝ) / 65536) 254 := by
  have g0 := band_0320
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0321
  exact g1

end RH1E6S06
open RH1E6S06 in
theorem solution : RS5.BandZeros ((27723441081 : ℝ) / 65536) ((27732859415 : ℝ) / 65536) 254 := by
  apply RH1E6S06.part_040_0 <;> assumption
