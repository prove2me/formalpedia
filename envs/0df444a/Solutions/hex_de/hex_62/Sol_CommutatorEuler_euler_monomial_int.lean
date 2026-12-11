-- Prove2me | solution 1 for CommutatorEuler.euler_monomial_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:12:55.276715+00:00
-- url     : https://prove2.me/submissions/f802a250-6210-47a8-a269-88d5722594b1

import Definitions.hex_a6.hex_4b.Def_CommutatorEuler_824AEH

open CommutatorEuler

theorem solution (d j : Nat) (c : Int) :
    ((d : Int) + 4) * c + ((d : Int) - 2 * (j : Int)) * c =
    2 * ((d : Int) + 2 - (j : Int)) * c := by
  have h1 : ((d : Int) + 4) + ((d : Int) - 2 * (j : Int)) = 2 * ((d : Int) + 2 - (j : Int)) := by omega
  rw [← Int.add_mul, h1]
