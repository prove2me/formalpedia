-- Prove2me | solution 1 for RH1E6S09.part_070_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T14:22:57.769393+00:00
-- url     : https://prove2.me/submissions/d3e4613b-aa23-4c16-afa8-f6f0abebc3aa

import Definitions.hex_1e.hex_c7.Def_RH1E6S09_D070_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S09

theorem band_0562 : RS5.BandZeros ((38619512888 : ℝ) / 65536) ((38624089622 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S09_0562.s0 RH1E6S09_0562.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S09_0562.s0 RH1E6S09_0562.rest = RH1E6S09_0562.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S09_0562.s0 :: RH1E6S09_0562.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S09_0562.s0.t = ((38619512888 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0562.s0]
  have e1 : RH1E6S09_0562.sL.t = ((38624089622 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0562.sL]
  rw [e0, e1] at h
  exact h

theorem band_0563 : RS5.BandZeros ((38624089622 : ℝ) / 65536) ((38628675301 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S09_0563.s0 RH1E6S09_0563.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S09_0563.s0 RH1E6S09_0563.rest = RH1E6S09_0563.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S09_0563.s0 :: RH1E6S09_0563.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S09_0563.s0.t = ((38624089622 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0563.s0]
  have e1 : RH1E6S09_0563.sL.t = ((38628675301 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0563.sL]
  rw [e0, e1] at h
  exact h

theorem part_070_1 : RS5.BandZeros ((38619512888 : ℝ) / 65536) ((38628675301 : ℝ) / 65536) 254 := by
  have g0 := band_0562
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0563
  exact g1

end RH1E6S09
open RH1E6S09 in
theorem solution : RS5.BandZeros ((38619512888 : ℝ) / 65536) ((38628675301 : ℝ) / 65536) 254 := by
  apply RH1E6S09.part_070_1 <;> assumption
