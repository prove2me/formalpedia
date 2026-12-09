-- Prove2me | solution 1 for RH1E6S01.part_076_3
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T02:03:19.025177+00:00
-- url     : https://prove2.me/submissions/e9436177-c434-44fc-a475-b46576e8366a

import Definitions.hex_8d.hex_a9.Def_RH1E6S01_D076_3
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S01

theorem band_0614 : RS5.BandZeros ((12970528588 : ℝ) / 65536) ((12975557550 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S01_0614.s0 RH1E6S01_0614.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S01_0614.s0 RH1E6S01_0614.rest = RH1E6S01_0614.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S01_0614.s0 :: RH1E6S01_0614.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S01_0614.s0.t = ((12970528588 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S01_0614.s0]
  have e1 : RH1E6S01_0614.sL.t = ((12975557550 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S01_0614.sL]
  rw [e0, e1] at h
  exact h

theorem band_0615 : RS5.BandZeros ((12975557550 : ℝ) / 65536) ((12980636013 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S01_0615.s0 RH1E6S01_0615.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S01_0615.s0 RH1E6S01_0615.rest = RH1E6S01_0615.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S01_0615.s0 :: RH1E6S01_0615.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S01_0615.s0.t = ((12975557550 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S01_0615.s0]
  have e1 : RH1E6S01_0615.sL.t = ((12980636013 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S01_0615.sL]
  rw [e0, e1] at h
  exact h

theorem part_076_3 : RS5.BandZeros ((12970528588 : ℝ) / 65536) ((12980636013 : ℝ) / 65536) 254 := by
  have g0 := band_0614
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0615
  exact g1

end RH1E6S01
open RH1E6S01 in
theorem solution : RS5.BandZeros ((12970528588 : ℝ) / 65536) ((12980636013 : ℝ) / 65536) 254 := by
  apply RH1E6S01.part_076_3 <;> assumption
