-- Prove2me | solution 1 for RH1E6S06.part_061_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T20:41:57.581232+00:00
-- url     : https://prove2.me/submissions/7111576f-de25-462f-a34d-7598b4d9e574

import Definitions.hex_9b.hex_ed.Def_RH1E6S06_D061_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S06

theorem band_0494 : RS5.BandZeros ((28540858619 : ℝ) / 65536) ((28545546785 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S06_0494.s0 RH1E6S06_0494.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S06_0494.s0 RH1E6S06_0494.rest = RH1E6S06_0494.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S06_0494.s0 :: RH1E6S06_0494.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S06_0494.s0.t = ((28540858619 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0494.s0]
  have e1 : RH1E6S06_0494.sL.t = ((28545546785 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0494.sL]
  rw [e0, e1] at h
  exact h

theorem band_0495 : RS5.BandZeros ((28545546785 : ℝ) / 65536) ((28550228168 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S06_0495.s0 RH1E6S06_0495.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S06_0495.s0 RH1E6S06_0495.rest = RH1E6S06_0495.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S06_0495.s0 :: RH1E6S06_0495.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S06_0495.s0.t = ((28545546785 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0495.s0]
  have e1 : RH1E6S06_0495.sL.t = ((28550228168 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0495.sL]
  rw [e0, e1] at h
  exact h

theorem part_061_3 : RS5.BandZeros ((28540858619 : ℝ) / 65536) ((28550228168 : ℝ) / 65536) 254 := by
  have g0 := band_0494
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0495
  exact g1

end RH1E6S06
open RH1E6S06 in
theorem solution : RS5.BandZeros ((28540858619 : ℝ) / 65536) ((28550228168 : ℝ) / 65536) 254 := by
  apply RH1E6S06.part_061_3 <;> assumption
