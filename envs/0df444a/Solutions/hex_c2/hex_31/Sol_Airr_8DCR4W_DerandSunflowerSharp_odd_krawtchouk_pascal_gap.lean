-- Prove2me | solution 1 for Airr_8DCR4W.DerandSunflowerSharp.odd_krawtchouk_pascal_gap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T08:13:02.250049+00:00
-- url     : https://prove2.me/submissions/d110dab9-0494-4cae-a9fb-be51579fb54d

import Definitions.hex_cb.hex_6c.Def_DerandSunflowerSharp_8DCR4W

open Airr_8DCR4W.DerandSunflowerSharp Airr_8DCR4W.DerandSunflowerSharp.RatQ Airr_8DCR4W DerandSunflowerSharp RatQ

theorem solution (n : Nat) :
    ∀ k : Nat, 2 * sumBinom n k = sumBinom (n + 1) k + binom n k := by
  intro k
  induction k with
  | zero => simp [sumBinom, binom]
  | succ k ih =>
    have h : binom (n+1) (k+1) = binom n k + binom n (k+1) := rfl
    simp only [sumBinom] at *
    rw [h]
    omega
