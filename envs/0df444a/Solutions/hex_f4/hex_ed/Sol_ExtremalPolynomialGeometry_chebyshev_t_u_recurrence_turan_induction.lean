-- Prove2me | solution 1 for ExtremalPolynomialGeometry.chebyshev_t_u_recurrence_turan_induction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:42:18.865014+00:00
-- url     : https://prove2.me/submissions/c604ec42-287b-4c76-9658-ab9de84fb0a9

import Definitions.hex_be.hex_64.Def_ExtremalPolynomialGeometry_8ATAFT
import Theorems.hex_ec.hex_83.Thm_ExtremalPolynomialGeometry_cheb_pell
import Theorems.hex_04.hex_06.Thm_ExtremalPolynomialGeometry_cheb_step1

open ExtremalPolynomialGeometry

theorem solution (n : Nat) (x : Int) :
    chebT (n + 1) x ^ 2 - chebT n x * chebT (n + 2) x = 1 - x ^ 2 ∧
    chebU (n + 1) x ^ 2 - chebU n x * chebU (n + 2) x = 1 := by
  have hpT := cheb_pell x n
  have h1 := cheb_step1 x n
  have h2 := cheb_step1 x (n + 1)
  have hU1 : chebU n x = chebU0 (n + 1) x := rfl
  have hU2 : chebU (n + 1) x = chebU0 (n + 2) x := rfl
  have hU3 : chebU (n + 2) x = 2 * x * chebU (n + 1) x - chebU n x := rfl
  have hP2 := cheb_pell x (n + 1)
  constructor
  · rw [h2.1, h1.1, h1.2]; grind
  · rw [hU3, hU2, hU1, h2.2]; grind
