-- Prove2me | solution 2 for Airr_8DCR4W.DerandSunflowerSharp.hadamard_krawtchouk_tightness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:36:08.012632+00:00
-- url     : https://prove2.me/submissions/0b5c5c6b-b546-4a0d-a7ee-158efce40c42

import Definitions.hex_cb.hex_6c.Def_DerandSunflowerSharp_8DCR4W
import Theorems.hex_a0.hex_3a.Thm_Airr_8DCR4W_DerandSunflowerSharp_binom_one_right
import Theorems.hex_04.hex_b1.Thm_Airr_8DCR4W_DerandSunflowerSharp_binom_zero_right

open Airr_8DCR4W.DerandSunflowerSharp Airr_8DCR4W.DerandSunflowerSharp.RatQ Airr_8DCR4W DerandSunflowerSharp RatQ

theorem solution (m : Nat) :
    sumBinom (2 ^ m - 1) 1 = 2 ^ m := by
  unfold sumBinom
  unfold sumBinom
  rw [binom_zero_right, binom_one_right]
  have hpow : 2 ^ m ≥ 1 := Nat.one_le_pow m 2 (by omega)
  omega
