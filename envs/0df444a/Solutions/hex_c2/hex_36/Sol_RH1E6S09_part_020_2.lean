-- Prove2me | solution 1 for RH1E6S09.part_020_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T09:06:32.723184+00:00
-- url     : https://prove2.me/submissions/ab2bf717-d1a8-4961-bb7d-41ef1ec7ef8c

import Definitions.hex_f9.hex_df.Def_RH1E6S09_D020_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S09

theorem band_0164 : RS5.BandZeros ((36797760156 : ℝ) / 65536) ((36802335445 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S09_0164.s0 RH1E6S09_0164.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S09_0164.s0 RH1E6S09_0164.rest = RH1E6S09_0164.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S09_0164.s0 :: RH1E6S09_0164.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S09_0164.s0.t = ((36797760156 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0164.s0]
  have e1 : RH1E6S09_0164.sL.t = ((36802335445 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0164.sL]
  rw [e0, e1] at h
  exact h

theorem band_0165 : RS5.BandZeros ((36802335445 : ℝ) / 65536) ((36806917477 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S09_0165.s0 RH1E6S09_0165.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S09_0165.s0 RH1E6S09_0165.rest = RH1E6S09_0165.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S09_0165.s0 :: RH1E6S09_0165.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S09_0165.s0.t = ((36802335445 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0165.s0]
  have e1 : RH1E6S09_0165.sL.t = ((36806917477 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0165.sL]
  rw [e0, e1] at h
  exact h

theorem part_020_2 : RS5.BandZeros ((36797760156 : ℝ) / 65536) ((36806917477 : ℝ) / 65536) 254 := by
  have g0 := band_0164
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0165
  exact g1

end RH1E6S09
open RH1E6S09 in
theorem solution : RS5.BandZeros ((36797760156 : ℝ) / 65536) ((36806917477 : ℝ) / 65536) 254 := by
  apply RH1E6S09.part_020_2 <;> assumption
