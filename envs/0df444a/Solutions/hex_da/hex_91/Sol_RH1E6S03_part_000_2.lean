-- Prove2me | solution 1 for RH1E6S03.part_000_2
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T05:04:44.253592+00:00
-- url     : https://prove2.me/submissions/cee890c4-9794-4cf5-b4ee-0660d5b36a43

import Definitions.hex_19.hex_40.Def_RH1E6S03_D000_2
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S03

theorem band_0004 : RS5.BandZeros ((16403734225 : ℝ) / 65536) ((16408680875 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S03_0004.s0 RH1E6S03_0004.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S03_0004.s0 RH1E6S03_0004.rest = RH1E6S03_0004.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S03_0004.s0 :: RH1E6S03_0004.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S03_0004.s0.t = ((16403734225 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S03_0004.s0]
  have e1 : RH1E6S03_0004.sL.t = ((16408680875 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S03_0004.sL]
  rw [e0, e1] at h
  exact h

theorem band_0005 : RS5.BandZeros ((16408680875 : ℝ) / 65536) ((16413627384 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S03_0005.s0 RH1E6S03_0005.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S03_0005.s0 RH1E6S03_0005.rest = RH1E6S03_0005.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S03_0005.s0 :: RH1E6S03_0005.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S03_0005.s0.t = ((16408680875 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S03_0005.s0]
  have e1 : RH1E6S03_0005.sL.t = ((16413627384 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S03_0005.sL]
  rw [e0, e1] at h
  exact h

theorem part_000_2 : RS5.BandZeros ((16403734225 : ℝ) / 65536) ((16413627384 : ℝ) / 65536) 254 := by
  have g0 := band_0004
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0005
  exact g1

end RH1E6S03
open RH1E6S03 in
theorem solution : RS5.BandZeros ((16403734225 : ℝ) / 65536) ((16413627384 : ℝ) / 65536) 254 := by
  apply RH1E6S03.part_000_2 <;> assumption
