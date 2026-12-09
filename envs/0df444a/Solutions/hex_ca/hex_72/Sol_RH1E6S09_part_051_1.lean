-- Prove2me | solution 1 for RH1E6S09.part_051_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T10:31:39.744363+00:00
-- url     : https://prove2.me/submissions/ad04af13-e452-4181-aa04-93a91feeef70

import Definitions.hex_d2.hex_d4.Def_RH1E6S09_D051_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S09

theorem band_0410 : RS5.BandZeros ((37924690140 : ℝ) / 65536) ((37929247125 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S09_0410.s0 RH1E6S09_0410.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S09_0410.s0 RH1E6S09_0410.rest = RH1E6S09_0410.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S09_0410.s0 :: RH1E6S09_0410.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S09_0410.s0.t = ((37924690140 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0410.s0]
  have e1 : RH1E6S09_0410.sL.t = ((37929247125 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0410.sL]
  rw [e0, e1] at h
  exact h

theorem band_0411 : RS5.BandZeros ((37929247125 : ℝ) / 65536) ((37933827124 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S09_0411.s0 RH1E6S09_0411.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S09_0411.s0 RH1E6S09_0411.rest = RH1E6S09_0411.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S09_0411.s0 :: RH1E6S09_0411.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S09_0411.s0.t = ((37929247125 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0411.s0]
  have e1 : RH1E6S09_0411.sL.t = ((37933827124 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0411.sL]
  rw [e0, e1] at h
  exact h

theorem part_051_1 : RS5.BandZeros ((37924690140 : ℝ) / 65536) ((37933827124 : ℝ) / 65536) 254 := by
  have g0 := band_0410
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0411
  exact g1

end RH1E6S09
open RH1E6S09 in
theorem solution : RS5.BandZeros ((37924690140 : ℝ) / 65536) ((37933827124 : ℝ) / 65536) 254 := by
  apply RH1E6S09.part_051_1 <;> assumption
