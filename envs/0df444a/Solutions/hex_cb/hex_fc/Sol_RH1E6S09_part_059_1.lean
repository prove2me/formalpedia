-- Prove2me | solution 1 for RH1E6S09.part_059_1
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-21T13:16:37.467157+00:00
-- url     : https://prove2.me/submissions/1d021c17-edbe-42ab-9305-4b695a71aee7

import Definitions.hex_cd.hex_56.Def_RH1E6S09_D059_1
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S09

theorem band_0474 : RS5.BandZeros ((38217381150 : ℝ) / 65536) ((38221946859 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S09_0474.s0 RH1E6S09_0474.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S09_0474.s0 RH1E6S09_0474.rest = RH1E6S09_0474.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S09_0474.s0 :: RH1E6S09_0474.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S09_0474.s0.t = ((38217381150 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0474.s0]
  have e1 : RH1E6S09_0474.sL.t = ((38221946859 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0474.sL]
  rw [e0, e1] at h
  exact h

theorem band_0475 : RS5.BandZeros ((38221946859 : ℝ) / 65536) ((38226536733 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S09_0475.s0 RH1E6S09_0475.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S09_0475.s0 RH1E6S09_0475.rest = RH1E6S09_0475.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S09_0475.s0 :: RH1E6S09_0475.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S09_0475.s0.t = ((38221946859 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0475.s0]
  have e1 : RH1E6S09_0475.sL.t = ((38226536733 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S09_0475.sL]
  rw [e0, e1] at h
  exact h

theorem part_059_1 : RS5.BandZeros ((38217381150 : ℝ) / 65536) ((38226536733 : ℝ) / 65536) 254 := by
  have g0 := band_0474
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0475
  exact g1

end RH1E6S09
open RH1E6S09 in
theorem solution : RS5.BandZeros ((38217381150 : ℝ) / 65536) ((38226536733 : ℝ) / 65536) 254 := by
  apply RH1E6S09.part_059_1 <;> assumption
