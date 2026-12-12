-- Prove2me | solution 1 for ExtremalPolynomialGeometry.nikolskii_markov_r0_induction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:35:03.466894+00:00
-- url     : https://prove2.me/submissions/4d18616b-10a5-42b1-9d92-597e7813b7ff

import Definitions.hex_be.hex_64.Def_ExtremalPolynomialGeometry_8ATAFT

open ExtremalPolynomialGeometry

theorem solution : ∀ n : Nat, nikSumR0 n = (n + 1) ^ 2
  | 0 => rfl
  | n + 1 => by
    have ih := solution n
    simp only [nikSumR0]
    rw [ih]
    grind
