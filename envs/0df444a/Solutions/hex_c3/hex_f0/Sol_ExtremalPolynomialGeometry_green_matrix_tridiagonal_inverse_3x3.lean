-- Prove2me | solution 1 for ExtremalPolynomialGeometry.green_matrix_tridiagonal_inverse_3x3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:36:24.133419+00:00
-- url     : https://prove2.me/submissions/1af2baca-f846-4509-86d7-333233a0b8e2

import Definitions.hex_be.hex_64.Def_ExtremalPolynomialGeometry_8ATAFT

open ExtremalPolynomialGeometry

theorem solution (d1 d2 d3 : Int) :
    let a1 := d1
    let a2 := d1 + d2
    let a3 := d1 + d2 + d3
    let t11 := d2 * d3 + d1 * d3
    let t12 := -(d1 * d3)
    let t22 := d1 * d3 + d1 * d2
    let t23 := -(d1 * d2)
    let t33 := d1 * d2
    let detM := a1 * (a2 * a3 - a2 * a2) - a1 * (a1 * a3 - a2 * a1) + a1 * (a1 * a2 - a2 * a1)
    detM = d1 * d2 * d3 ∧
    -- Row 1 of M * T:
    a1 * t11 + a1 * t12 = d1 * d2 * d3 ∧
    a1 * t12 + a1 * t22 + a1 * t23 = 0 ∧
    a1 * t23 + a1 * t33 = 0 ∧
    -- Row 2 of M * T:
    a1 * t11 + a2 * t12 = 0 ∧
    a1 * t12 + a2 * t22 + a2 * t23 = d1 * d2 * d3 ∧
    a2 * t23 + a2 * t33 = 0 ∧
    -- Row 3 of M * T:
    a1 * t11 + a2 * t12 = 0 ∧
    a1 * t12 + a2 * t22 + a3 * t23 = 0 ∧
    a2 * t23 + a3 * t33 = d1 * d2 * d3 := by
  intro a1 a2 a3 t11 t12 t22 t23 t33 detM
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩
