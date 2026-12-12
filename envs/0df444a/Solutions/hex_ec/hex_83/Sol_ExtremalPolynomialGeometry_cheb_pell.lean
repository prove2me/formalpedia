-- Prove2me | solution 1 for ExtremalPolynomialGeometry.cheb_pell
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:41:42.779899+00:00
-- url     : https://prove2.me/submissions/e3949aa2-0fba-435f-a24e-e83d0814d641

import Definitions.hex_be.hex_64.Def_ExtremalPolynomialGeometry_8ATAFT
import Theorems.hex_04.hex_06.Thm_ExtremalPolynomialGeometry_cheb_step1

open ExtremalPolynomialGeometry

theorem solution (x : Int) :
    ∀ a : Nat, chebT a x ^ 2 + (1 - x ^ 2) * chebU0 a x ^ 2 = 1
  | 0 => by simp [chebT, chebU0]
  | a + 1 => by
    have ih := solution x a
    have h1 := cheb_step1 x a
    rw [h1.1, h1.2]
    grind
