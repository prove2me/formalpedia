-- Prove2me | solution 1 for RH1E6S00.part_006_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-19T21:02:29.264641+00:00
-- url     : https://prove2.me/submissions/e724ac41-1b0e-49f7-b342-cef5a2b479ae

import Definitions.hex_68.hex_01.Def_RH1E6S00_D006_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S00

theorem band_0048 : RS5.BandZeros ((6812524441 : ℝ) / 65536) ((6817929037 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S00_0048.s0 RH1E6S00_0048.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S00_0048.s0 RH1E6S00_0048.rest = RH1E6S00_0048.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S00_0048.s0 :: RH1E6S00_0048.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S00_0048.s0.t = ((6812524441 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S00_0048.s0]
  have e1 : RH1E6S00_0048.sL.t = ((6817929037 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S00_0048.sL]
  rw [e0, e1] at h
  exact h

theorem band_0049 : RS5.BandZeros ((6817929037 : ℝ) / 65536) ((6823301404 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S00_0049.s0 RH1E6S00_0049.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S00_0049.s0 RH1E6S00_0049.rest = RH1E6S00_0049.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S00_0049.s0 :: RH1E6S00_0049.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S00_0049.s0.t = ((6817929037 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S00_0049.s0]
  have e1 : RH1E6S00_0049.sL.t = ((6823301404 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S00_0049.sL]
  rw [e0, e1] at h
  exact h

theorem part_006_0 : RS5.BandZeros ((6812524441 : ℝ) / 65536) ((6823301404 : ℝ) / 65536) 254 := by
  have g0 := band_0048
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0049
  exact g1

end RH1E6S00
open RH1E6S00 in
theorem solution : RS5.BandZeros ((6812524441 : ℝ) / 65536) ((6823301404 : ℝ) / 65536) 254 := by
  apply RH1E6S00.part_006_0 <;> assumption
