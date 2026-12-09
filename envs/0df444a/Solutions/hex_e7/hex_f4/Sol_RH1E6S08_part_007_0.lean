-- Prove2me | solution 1 for RH1E6S08.part_007_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T04:17:28.158338+00:00
-- url     : https://prove2.me/submissions/111727be-1d5b-4661-bc79-05b7396a583f

import Definitions.hex_91.hex_44.Def_RH1E6S08_D007_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S08

theorem band_0056 : RS5.BandZeros ((33027454412 : ℝ) / 65536) ((33032102011 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S08_0056.s0 RH1E6S08_0056.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S08_0056.s0 RH1E6S08_0056.rest = RH1E6S08_0056.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S08_0056.s0 :: RH1E6S08_0056.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S08_0056.s0.t = ((33027454412 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0056.s0]
  have e1 : RH1E6S08_0056.sL.t = ((33032102011 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0056.sL]
  rw [e0, e1] at h
  exact h

theorem band_0057 : RS5.BandZeros ((33032102011 : ℝ) / 65536) ((33036724053 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S08_0057.s0 RH1E6S08_0057.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S08_0057.s0 RH1E6S08_0057.rest = RH1E6S08_0057.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S08_0057.s0 :: RH1E6S08_0057.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S08_0057.s0.t = ((33032102011 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0057.s0]
  have e1 : RH1E6S08_0057.sL.t = ((33036724053 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S08_0057.sL]
  rw [e0, e1] at h
  exact h

theorem part_007_0 : RS5.BandZeros ((33027454412 : ℝ) / 65536) ((33036724053 : ℝ) / 65536) 254 := by
  have g0 := band_0056
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0057
  exact g1

end RH1E6S08
open RH1E6S08 in
theorem solution : RS5.BandZeros ((33027454412 : ℝ) / 65536) ((33036724053 : ℝ) / 65536) 254 := by
  apply RH1E6S08.part_007_0 <;> assumption
