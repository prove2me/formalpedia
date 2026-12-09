-- Prove2me | solution 1 for RH1E6S00.part_067_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-19T23:01:46.711215+00:00
-- url     : https://prove2.me/submissions/f9a65caa-7f1f-4f82-b29a-61ab2ff56998

import Definitions.hex_46.hex_cc.Def_RH1E6S00_D067_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S00

theorem band_0536 : RS5.BandZeros ((9394761456 : ℝ) / 65536) ((9399982774 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S00_0536.s0 RH1E6S00_0536.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S00_0536.s0 RH1E6S00_0536.rest = RH1E6S00_0536.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S00_0536.s0 :: RH1E6S00_0536.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S00_0536.s0.t = ((9394761456 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S00_0536.s0]
  have e1 : RH1E6S00_0536.sL.t = ((9399982774 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S00_0536.sL]
  rw [e0, e1] at h
  exact h

theorem band_0537 : RS5.BandZeros ((9399982774 : ℝ) / 65536) ((9405162774 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S00_0537.s0 RH1E6S00_0537.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S00_0537.s0 RH1E6S00_0537.rest = RH1E6S00_0537.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S00_0537.s0 :: RH1E6S00_0537.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S00_0537.s0.t = ((9399982774 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S00_0537.s0]
  have e1 : RH1E6S00_0537.sL.t = ((9405162774 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S00_0537.sL]
  rw [e0, e1] at h
  exact h

theorem part_067_0 : RS5.BandZeros ((9394761456 : ℝ) / 65536) ((9405162774 : ℝ) / 65536) 254 := by
  have g0 := band_0536
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0537
  exact g1

end RH1E6S00
open RH1E6S00 in
theorem solution : RS5.BandZeros ((9394761456 : ℝ) / 65536) ((9405162774 : ℝ) / 65536) 254 := by
  apply RH1E6S00.part_067_0 <;> assumption
