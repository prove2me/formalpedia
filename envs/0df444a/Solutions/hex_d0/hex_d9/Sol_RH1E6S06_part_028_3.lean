-- Prove2me | solution 1 for RH1E6S06.part_028_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T18:24:40.781596+00:00
-- url     : https://prove2.me/submissions/f47f01cc-42d9-4516-8f48-f1f99e8e3aed

import Definitions.hex_54.hex_6f.Def_RH1E6S06_D028_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S06

theorem band_0230 : RS5.BandZeros ((27299792127 : ℝ) / 65536) ((27304507100 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S06_0230.s0 RH1E6S06_0230.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S06_0230.s0 RH1E6S06_0230.rest = RH1E6S06_0230.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S06_0230.s0 :: RH1E6S06_0230.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S06_0230.s0.t = ((27299792127 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0230.s0]
  have e1 : RH1E6S06_0230.sL.t = ((27304507100 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0230.sL]
  rw [e0, e1] at h
  exact h

theorem band_0231 : RS5.BandZeros ((27304507100 : ℝ) / 65536) ((27309215301 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S06_0231.s0 RH1E6S06_0231.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S06_0231.s0 RH1E6S06_0231.rest = RH1E6S06_0231.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S06_0231.s0 :: RH1E6S06_0231.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S06_0231.s0.t = ((27304507100 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0231.s0]
  have e1 : RH1E6S06_0231.sL.t = ((27309215301 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0231.sL]
  rw [e0, e1] at h
  exact h

theorem part_028_3 : RS5.BandZeros ((27299792127 : ℝ) / 65536) ((27309215301 : ℝ) / 65536) 254 := by
  have g0 := band_0230
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0231
  exact g1

end RH1E6S06
open RH1E6S06 in
theorem solution : RS5.BandZeros ((27299792127 : ℝ) / 65536) ((27309215301 : ℝ) / 65536) 254 := by
  apply RH1E6S06.part_028_3 <;> assumption
