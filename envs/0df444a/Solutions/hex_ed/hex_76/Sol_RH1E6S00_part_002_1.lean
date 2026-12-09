-- Prove2me | solution 1 for RH1E6S00.part_002_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-19T20:53:19.470429+00:00
-- url     : https://prove2.me/submissions/33b1ea8d-3043-4e38-a773-f8f9b085e242

import Definitions.hex_84.hex_61.Def_RH1E6S00_D002_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S00

theorem band_0018 : RS5.BandZeros ((6650848511 : ℝ) / 65536) ((6656234628 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S00_0018.s0 RH1E6S00_0018.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S00_0018.s0 RH1E6S00_0018.rest = RH1E6S00_0018.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S00_0018.s0 :: RH1E6S00_0018.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S00_0018.s0.t = ((6650848511 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S00_0018.s0]
  have e1 : RH1E6S00_0018.sL.t = ((6656234628 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S00_0018.sL]
  rw [e0, e1] at h
  exact h

theorem band_0019 : RS5.BandZeros ((6656234628 : ℝ) / 65536) ((6661630918 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S00_0019.s0 RH1E6S00_0019.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S00_0019.s0 RH1E6S00_0019.rest = RH1E6S00_0019.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S00_0019.s0 :: RH1E6S00_0019.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S00_0019.s0.t = ((6656234628 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S00_0019.s0]
  have e1 : RH1E6S00_0019.sL.t = ((6661630918 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S00_0019.sL]
  rw [e0, e1] at h
  exact h

theorem part_002_1 : RS5.BandZeros ((6650848511 : ℝ) / 65536) ((6661630918 : ℝ) / 65536) 254 := by
  have g0 := band_0018
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0019
  exact g1

end RH1E6S00
open RH1E6S00 in
theorem solution : RS5.BandZeros ((6650848511 : ℝ) / 65536) ((6661630918 : ℝ) / 65536) 254 := by
  apply RH1E6S00.part_002_1 <;> assumption
