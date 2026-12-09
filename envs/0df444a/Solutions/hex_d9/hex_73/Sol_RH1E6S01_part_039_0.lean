-- Prove2me | solution 1 for RH1E6S01.part_039_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T00:41:10.460399+00:00
-- url     : https://prove2.me/submissions/1f2e1e99-e5e2-43f2-a9e3-f3c7686f3de8

import Definitions.hex_2f.hex_92.Def_RH1E6S01_D039_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S01

theorem band_0312 : RS5.BandZeros ((11436606716 : ℝ) / 65536) ((11441727705 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S01_0312.s0 RH1E6S01_0312.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S01_0312.s0 RH1E6S01_0312.rest = RH1E6S01_0312.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S01_0312.s0 :: RH1E6S01_0312.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S01_0312.s0.t = ((11436606716 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S01_0312.s0]
  have e1 : RH1E6S01_0312.sL.t = ((11441727705 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S01_0312.sL]
  rw [e0, e1] at h
  exact h

theorem band_0313 : RS5.BandZeros ((11441727705 : ℝ) / 65536) ((11446838409 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S01_0313.s0 RH1E6S01_0313.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S01_0313.s0 RH1E6S01_0313.rest = RH1E6S01_0313.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S01_0313.s0 :: RH1E6S01_0313.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S01_0313.s0.t = ((11441727705 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S01_0313.s0]
  have e1 : RH1E6S01_0313.sL.t = ((11446838409 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S01_0313.sL]
  rw [e0, e1] at h
  exact h

theorem part_039_0 : RS5.BandZeros ((11436606716 : ℝ) / 65536) ((11446838409 : ℝ) / 65536) 254 := by
  have g0 := band_0312
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0313
  exact g1

end RH1E6S01
open RH1E6S01 in
theorem solution : RS5.BandZeros ((11436606716 : ℝ) / 65536) ((11446838409 : ℝ) / 65536) 254 := by
  apply RH1E6S01.part_039_0 <;> assumption
