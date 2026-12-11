-- Prove2me | solution 2 for Airr_8DCR4W.DerandSunflowerSharp.odd_krawtchouk_pascal_gap
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:36:41.489557+00:00
-- url     : https://prove2.me/submissions/056062da-98c4-4799-9aa4-d90c6cbd5af8

import Definitions.hex_cb.hex_6c.Def_DerandSunflowerSharp_8DCR4W
import Theorems.hex_04.hex_b1.Thm_Airr_8DCR4W_DerandSunflowerSharp_binom_zero_right

open Airr_8DCR4W.DerandSunflowerSharp Airr_8DCR4W.DerandSunflowerSharp.RatQ Airr_8DCR4W DerandSunflowerSharp RatQ

theorem solution (n : Nat) :
    ∀ k : Nat, 2 * sumBinom n k = sumBinom (n + 1) k + binom n k := by
  intro k
  induction k with
  | zero =>
    unfold sumBinom
    rw [binom_zero_right, binom_zero_right]
  | succ j ih =>
    unfold sumBinom
    have hpas : binom (n + 1) (j + 1) = binom n j + binom n (j + 1) := rfl
    rw [hpas]
    omega
