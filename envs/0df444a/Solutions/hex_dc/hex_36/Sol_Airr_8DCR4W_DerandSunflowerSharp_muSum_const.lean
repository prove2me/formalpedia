-- Prove2me | solution 1 for Airr_8DCR4W.DerandSunflowerSharp.muSum_const
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:03:39.280698+00:00
-- url     : https://prove2.me/submissions/2116791d-1563-4617-9f11-518fcc0bf4de

import Definitions.hex_cb.hex_6c.Def_DerandSunflowerSharp_8DCR4W

open Airr_8DCR4W.DerandSunflowerSharp Airr_8DCR4W.DerandSunflowerSharp.RatQ Airr_8DCR4W DerandSunflowerSharp RatQ

theorem solution (a b c : Int) :
    ∀ m : Nat, muSum a b m (fun _ => c) = (a + b) ^ m * c
  | 0 => by unfold muSum; simp only [Int.pow_zero, Int.one_mul]
  | m + 1 => by
    unfold muSum
    rw [solution a b c m]
    have h1 : b * ((a + b) ^ m * c) + a * ((a + b) ^ m * c) = (b + a) * ((a + b) ^ m * c) :=
      (Int.add_mul b a _).symm
    rw [h1, Int.add_comm b a, ← Int.mul_assoc, ← Int.pow_succ']
