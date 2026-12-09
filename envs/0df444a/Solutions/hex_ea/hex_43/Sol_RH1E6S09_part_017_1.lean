-- Prove2me | solution 1 for RH1E6S09.part_017_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T08:58:26.879747+00:00
-- url     : https://prove2.me/submissions/b457a0a7-22db-4499-b57a-f88536fc95a2

import Definitions.hex_68.hex_d3.Def_RH1E6S09_D017_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S09

theorem band_0138 : RS5.BandZeros ((36678473124 : ℝ) / 65536) ((36683075119 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S09_0138.s0 RH1E6S09_0138.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S09_0138.s0 RH1E6S09_0138.rest = RH1E6S09_0138.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S09_0138.s0 :: RH1E6S09_0138.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S09_0138.s0.t = ((36678473124 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0138.s0]
  have e1 : RH1E6S09_0138.sL.t = ((36683075119 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0138.sL]
  rw [e0, e1] at h
  exact h

theorem band_0139 : RS5.BandZeros ((36683075119 : ℝ) / 65536) ((36687631826 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S09_0139.s0 RH1E6S09_0139.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S09_0139.s0 RH1E6S09_0139.rest = RH1E6S09_0139.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S09_0139.s0 :: RH1E6S09_0139.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S09_0139.s0.t = ((36683075119 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0139.s0]
  have e1 : RH1E6S09_0139.sL.t = ((36687631826 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0139.sL]
  rw [e0, e1] at h
  exact h

theorem part_017_1 : RS5.BandZeros ((36678473124 : ℝ) / 65536) ((36687631826 : ℝ) / 65536) 254 := by
  have g0 := band_0138
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0139
  exact g1

end RH1E6S09
open RH1E6S09 in
theorem solution : RS5.BandZeros ((36678473124 : ℝ) / 65536) ((36687631826 : ℝ) / 65536) 254 := by
  apply RH1E6S09.part_017_1 <;> assumption
