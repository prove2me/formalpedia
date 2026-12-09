-- Prove2me | solution 1 for RH1E6S13.part_078_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-23T01:36:01.588362+00:00
-- url     : https://prove2.me/submissions/ed24ec2a-f648-416e-a284-8d5b3cfe3c43

import Definitions.hex_65.hex_93.Def_RH1E6S13_D078_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S13

theorem band_0630 : RS5.BandZeros ((51963590211 : ℝ) / 65536) ((51968033779 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S13_0630.s0 RH1E6S13_0630.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S13_0630.s0 RH1E6S13_0630.rest = RH1E6S13_0630.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S13_0630.s0 :: RH1E6S13_0630.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S13_0630.s0.t = ((51963590211 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0630.s0]
  have e1 : RH1E6S13_0630.sL.t = ((51968033779 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0630.sL]
  rw [e0, e1] at h
  exact h

theorem band_0631 : RS5.BandZeros ((51968033779 : ℝ) / 65536) ((51972494843 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S13_0631.s0 RH1E6S13_0631.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S13_0631.s0 RH1E6S13_0631.rest = RH1E6S13_0631.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S13_0631.s0 :: RH1E6S13_0631.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S13_0631.s0.t = ((51968033779 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0631.s0]
  have e1 : RH1E6S13_0631.sL.t = ((51972494843 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S13_0631.sL]
  rw [e0, e1] at h
  exact h

theorem part_078_3 : RS5.BandZeros ((51963590211 : ℝ) / 65536) ((51972494843 : ℝ) / 65536) 254 := by
  have g0 := band_0630
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0631
  exact g1

end RH1E6S13
open RH1E6S13 in
theorem solution : RS5.BandZeros ((51963590211 : ℝ) / 65536) ((51972494843 : ℝ) / 65536) 254 := by
  apply RH1E6S13.part_078_3 <;> assumption
