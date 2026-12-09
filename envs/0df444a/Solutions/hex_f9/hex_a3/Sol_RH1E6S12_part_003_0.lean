-- Prove2me | solution 1 for RH1E6S12.part_003_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-22T07:36:50.418822+00:00
-- url     : https://prove2.me/submissions/9a8f2ca0-4743-41de-9f4e-c6854fbfabb4

import Definitions.hex_7d.hex_ec.Def_RH1E6S12_D003_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S12

theorem band_0024 : RS5.BandZeros ((45983212967 : ℝ) / 65536) ((45987690053 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S12_0024.s0 RH1E6S12_0024.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S12_0024.s0 RH1E6S12_0024.rest = RH1E6S12_0024.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S12_0024.s0 :: RH1E6S12_0024.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S12_0024.s0.t = ((45983212967 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S12_0024.s0]
  have e1 : RH1E6S12_0024.sL.t = ((45987690053 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S12_0024.sL]
  rw [e0, e1] at h
  exact h

theorem band_0025 : RS5.BandZeros ((45987690053 : ℝ) / 65536) ((45992204672 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S12_0025.s0 RH1E6S12_0025.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S12_0025.s0 RH1E6S12_0025.rest = RH1E6S12_0025.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S12_0025.s0 :: RH1E6S12_0025.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S12_0025.s0.t = ((45987690053 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S12_0025.s0]
  have e1 : RH1E6S12_0025.sL.t = ((45992204672 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S12_0025.sL]
  rw [e0, e1] at h
  exact h

theorem part_003_0 : RS5.BandZeros ((45983212967 : ℝ) / 65536) ((45992204672 : ℝ) / 65536) 254 := by
  have g0 := band_0024
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0025
  exact g1

end RH1E6S12
open RH1E6S12 in
theorem solution : RS5.BandZeros ((45983212967 : ℝ) / 65536) ((45992204672 : ℝ) / 65536) 254 := by
  apply RH1E6S12.part_003_0 <;> assumption
