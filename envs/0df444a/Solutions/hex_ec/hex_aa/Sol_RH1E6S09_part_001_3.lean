-- Prove2me | solution 1 for RH1E6S09.part_001_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T08:14:25.233187+00:00
-- url     : https://prove2.me/submissions/0319bb2b-a749-4c06-9c35-ba37c6aea7cc

import Definitions.hex_2c.hex_50.Def_RH1E6S09_D001_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S09

theorem band_0014 : RS5.BandZeros ((36109099534 : ℝ) / 65536) ((36113694249 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S09_0014.s0 RH1E6S09_0014.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S09_0014.s0 RH1E6S09_0014.rest = RH1E6S09_0014.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S09_0014.s0 :: RH1E6S09_0014.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S09_0014.s0.t = ((36109099534 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0014.s0]
  have e1 : RH1E6S09_0014.sL.t = ((36113694249 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0014.sL]
  rw [e0, e1] at h
  exact h

theorem band_0015 : RS5.BandZeros ((36113694249 : ℝ) / 65536) ((36118297957 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S09_0015.s0 RH1E6S09_0015.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S09_0015.s0 RH1E6S09_0015.rest = RH1E6S09_0015.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S09_0015.s0 :: RH1E6S09_0015.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S09_0015.s0.t = ((36113694249 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0015.s0]
  have e1 : RH1E6S09_0015.sL.t = ((36118297957 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0015.sL]
  rw [e0, e1] at h
  exact h

theorem part_001_3 : RS5.BandZeros ((36109099534 : ℝ) / 65536) ((36118297957 : ℝ) / 65536) 254 := by
  have g0 := band_0014
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0015
  exact g1

end RH1E6S09
open RH1E6S09 in
theorem solution : RS5.BandZeros ((36109099534 : ℝ) / 65536) ((36118297957 : ℝ) / 65536) 254 := by
  apply RH1E6S09.part_001_3 <;> assumption
