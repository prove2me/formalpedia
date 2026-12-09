-- Prove2me | solution 1 for RH1E6S06.part_069_0
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-20T21:39:09.858646+00:00
-- url     : https://prove2.me/submissions/3644cdd3-ee79-4054-bb42-e71f78793f9d

import Definitions.hex_51.hex_0d.Def_RH1E6S06_D069_0
import Definitions.hex_5b.hex_e3.Def_ArdaRS_BandSharp
import Theorems.hex_99.hex_e3.Thm_RS5_BandZeros_glue
import Theorems.hex_41.hex_d6.Thm_RS5_bandZeros_of_ok_prime
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH1E6S06

theorem band_0552 : RS5.BandZeros ((28812863885 : ℝ) / 65536) ((28817542332 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S06_0552.s0 RH1E6S06_0552.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S06_0552.s0 RH1E6S06_0552.rest = RH1E6S06_0552.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S06_0552.s0 :: RH1E6S06_0552.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S06_0552.s0.t = ((28812863885 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0552.s0]
  have e1 : RH1E6S06_0552.sL.t = ((28817542332 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0552.sL]
  rw [e0, e1] at h
  exact h

theorem band_0553 : RS5.BandZeros ((28817542332 : ℝ) / 65536) ((28822222776 : ℝ) / 65536) 127 := by
  have h := RS5.bandZeros_of_ok_prime RH1E6S06_0553.s0 RH1E6S06_0553.rest (by decide +kernel)
  have hl : RS5.lastOf RH1E6S06_0553.s0 RH1E6S06_0553.rest = RH1E6S06_0553.sL := rfl
  have hc : RS5.chgBy RS5.Sample.pos (RH1E6S06_0553.s0 :: RH1E6S06_0553.rest) = 127 := by decide +kernel
  rw [hl, hc] at h
  have e0 : RH1E6S06_0553.s0.t = ((28817542332 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0553.s0]
  have e1 : RH1E6S06_0553.sL.t = ((28822222776 : ℝ) / 65536) := by norm_num [RS5.Sample.t, RH1E6S06_0553.sL]
  rw [e0, e1] at h
  exact h

theorem part_069_0 : RS5.BandZeros ((28812863885 : ℝ) / 65536) ((28822222776 : ℝ) / 65536) 254 := by
  have g0 := band_0552
  have g1 := RS5.BandZeros.glue (by norm_num) (by norm_num) g0 band_0553
  exact g1

end RH1E6S06
open RH1E6S06 in
theorem solution : RS5.BandZeros ((28812863885 : ℝ) / 65536) ((28822222776 : ℝ) / 65536) 254 := by
  apply RH1E6S06.part_069_0 <;> assumption
