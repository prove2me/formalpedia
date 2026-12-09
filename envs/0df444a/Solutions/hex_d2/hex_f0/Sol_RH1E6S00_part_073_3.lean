-- Prove2me | solution 1 for RH1E6S00.part_073_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-19T23:15:58.243038+00:00
-- url     : https://prove2.me/submissions/d494da9c-b92b-402e-94f9-5746dce10eac

import Definitions.hex_96.hex_70.Def_RH1E6S00_D073_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S00

theorem band_0590 : RS5.BandZeros ((9675741629 : ℝ) / 65536) ((9680937436 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S00_0590.s0 RH1E6S00_0590.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S00_0590.s0 RH1E6S00_0590.rest = RH1E6S00_0590.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S00_0590.s0 :: RH1E6S00_0590.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S00_0590.s0.t = ((9675741629 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S00_0590.s0]
  have e1 : RH1E6S00_0590.sL.t = ((9680937436 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S00_0590.sL]
  rw [e0, e1] at h
  exact h

theorem band_0591 : RS5.BandZeros ((9680937436 : ℝ) / 65536) ((9686122739 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S00_0591.s0 RH1E6S00_0591.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S00_0591.s0 RH1E6S00_0591.rest = RH1E6S00_0591.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S00_0591.s0 :: RH1E6S00_0591.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S00_0591.s0.t = ((9680937436 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S00_0591.s0]
  have e1 : RH1E6S00_0591.sL.t = ((9686122739 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S00_0591.sL]
  rw [e0, e1] at h
  exact h

theorem part_073_3 : RS5.BandZeros ((9675741629 : ℝ) / 65536) ((9686122739 : ℝ) / 65536) 254 := by
  have g0 := band_0590
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0591
  exact g1

end RH1E6S00
open RH1E6S00 in
theorem solution : RS5.BandZeros ((9675741629 : ℝ) / 65536) ((9686122739 : ℝ) / 65536) 254 := by
  apply RH1E6S00.part_073_3 <;> assumption
