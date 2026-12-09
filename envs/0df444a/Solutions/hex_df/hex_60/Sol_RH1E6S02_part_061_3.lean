-- Prove2me | solution 1 for RH1E6S02.part_061_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T04:18:25.824993+00:00
-- url     : https://prove2.me/submissions/c2425e60-59ac-4e2f-a013-27cec44d753c

import Definitions.hex_f9.hex_6c.Def_RH1E6S02_D061_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S02

theorem band_0494 : RS5.BandZeros ((15577704714 : ℝ) / 65536) ((15582658084 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S02_0494.s0 RH1E6S02_0494.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S02_0494.s0 RH1E6S02_0494.rest = RH1E6S02_0494.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S02_0494.s0 :: RH1E6S02_0494.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S02_0494.s0.t = ((15577704714 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S02_0494.s0]
  have e1 : RH1E6S02_0494.sL.t = ((15582658084 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S02_0494.sL]
  rw [e0, e1] at h
  exact h

theorem band_0495 : RS5.BandZeros ((15582658084 : ℝ) / 65536) ((15587599155 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S02_0495.s0 RH1E6S02_0495.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S02_0495.s0 RH1E6S02_0495.rest = RH1E6S02_0495.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S02_0495.s0 :: RH1E6S02_0495.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S02_0495.s0.t = ((15582658084 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S02_0495.s0]
  have e1 : RH1E6S02_0495.sL.t = ((15587599155 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S02_0495.sL]
  rw [e0, e1] at h
  exact h

theorem part_061_3 : RS5.BandZeros ((15577704714 : ℝ) / 65536) ((15587599155 : ℝ) / 65536) 254 := by
  have g0 := band_0494
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0495
  exact g1

end RH1E6S02
open RH1E6S02 in
theorem solution : RS5.BandZeros ((15577704714 : ℝ) / 65536) ((15587599155 : ℝ) / 65536) 254 := by
  apply RH1E6S02.part_061_3 <;> assumption
