-- Prove2me | solution 1 for RH1E6S09.part_081_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T15:51:23.637311+00:00
-- url     : https://prove2.me/submissions/2874f387-0f52-4331-aa38-72f45b1e4bfe

import Definitions.hex_71.hex_30.Def_RH1E6S09_D081_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S09

theorem band_0648 : RS5.BandZeros ((39012179174 : ℝ) / 65536) ((39016751583 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S09_0648.s0 RH1E6S09_0648.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S09_0648.s0 RH1E6S09_0648.rest = RH1E6S09_0648.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S09_0648.s0 :: RH1E6S09_0648.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S09_0648.s0.t = ((39012179174 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0648.s0]
  have e1 : RH1E6S09_0648.sL.t = ((39016751583 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0648.sL]
  rw [e0, e1] at h
  exact h

theorem band_0649 : RS5.BandZeros ((39016751583 : ℝ) / 65536) ((39021318971 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S09_0649.s0 RH1E6S09_0649.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S09_0649.s0 RH1E6S09_0649.rest = RH1E6S09_0649.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S09_0649.s0 :: RH1E6S09_0649.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S09_0649.s0.t = ((39016751583 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0649.s0]
  have e1 : RH1E6S09_0649.sL.t = ((39021318971 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0649.sL]
  rw [e0, e1] at h
  exact h

theorem part_081_0 : RS5.BandZeros ((39012179174 : ℝ) / 65536) ((39021318971 : ℝ) / 65536) 254 := by
  have g0 := band_0648
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0649
  exact g1

end RH1E6S09
open RH1E6S09 in
theorem solution : RS5.BandZeros ((39012179174 : ℝ) / 65536) ((39021318971 : ℝ) / 65536) 254 := by
  apply RH1E6S09.part_081_0 <;> assumption
