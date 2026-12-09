-- Prove2me | solution 1 for RH1E6S05.part_062_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T15:43:26.139458+00:00
-- url     : https://prove2.me/submissions/de57eb85-01ba-4a41-917c-0846a7cc2241

import Definitions.hex_e8.hex_17.Def_RH1E6S05_D062_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S05

theorem band_0496 : RS5.BandZeros ((25300443492 : ℝ) / 65536) ((25305205104 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S05_0496.s0 RH1E6S05_0496.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S05_0496.s0 RH1E6S05_0496.rest = RH1E6S05_0496.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S05_0496.s0 :: RH1E6S05_0496.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S05_0496.s0.t = ((25300443492 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S05_0496.s0]
  have e1 : RH1E6S05_0496.sL.t = ((25305205104 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S05_0496.sL]
  rw [e0, e1] at h
  exact h

theorem band_0497 : RS5.BandZeros ((25305205104 : ℝ) / 65536) ((25309919953 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S05_0497.s0 RH1E6S05_0497.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S05_0497.s0 RH1E6S05_0497.rest = RH1E6S05_0497.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S05_0497.s0 :: RH1E6S05_0497.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S05_0497.s0.t = ((25305205104 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S05_0497.s0]
  have e1 : RH1E6S05_0497.sL.t = ((25309919953 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S05_0497.sL]
  rw [e0, e1] at h
  exact h

theorem part_062_0 : RS5.BandZeros ((25300443492 : ℝ) / 65536) ((25309919953 : ℝ) / 65536) 254 := by
  have g0 := band_0496
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0497
  exact g1

end RH1E6S05
open RH1E6S05 in
theorem solution : RS5.BandZeros ((25300443492 : ℝ) / 65536) ((25309919953 : ℝ) / 65536) 254 := by
  apply RH1E6S05.part_062_0 <;> assumption
