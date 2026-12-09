-- Prove2me | solution 1 for RH1E6S07.part_013_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T23:31:36.206632+00:00
-- url     : https://prove2.me/submissions/c99cbc1d-0802-41b4-b29b-68ecbc168b00

import Definitions.hex_94.hex_15.Def_RH1E6S07_D013_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S07

theorem band_0106 : RS5.BandZeros ((29986714030 : ℝ) / 65536) ((29991356903 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S07_0106.s0 RH1E6S07_0106.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S07_0106.s0 RH1E6S07_0106.rest = RH1E6S07_0106.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S07_0106.s0 :: RH1E6S07_0106.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S07_0106.s0.t = ((29986714030 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S07_0106.s0]
  have e1 : RH1E6S07_0106.sL.t = ((29991356903 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S07_0106.sL]
  rw [e0, e1] at h
  exact h

theorem band_0107 : RS5.BandZeros ((29991356903 : ℝ) / 65536) ((29996031538 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S07_0107.s0 RH1E6S07_0107.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S07_0107.s0 RH1E6S07_0107.rest = RH1E6S07_0107.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S07_0107.s0 :: RH1E6S07_0107.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S07_0107.s0.t = ((29991356903 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S07_0107.s0]
  have e1 : RH1E6S07_0107.sL.t = ((29996031538 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S07_0107.sL]
  rw [e0, e1] at h
  exact h

theorem part_013_1 : RS5.BandZeros ((29986714030 : ℝ) / 65536) ((29996031538 : ℝ) / 65536) 254 := by
  have g0 := band_0106
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0107
  exact g1

end RH1E6S07
open RH1E6S07 in
theorem solution : RS5.BandZeros ((29986714030 : ℝ) / 65536) ((29996031538 : ℝ) / 65536) 254 := by
  apply RH1E6S07.part_013_1 <;> assumption
