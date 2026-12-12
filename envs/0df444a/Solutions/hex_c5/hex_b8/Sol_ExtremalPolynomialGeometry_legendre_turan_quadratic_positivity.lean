-- Prove2me | solution 1 for ExtremalPolynomialGeometry.legendre_turan_quadratic_positivity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:42:52.291252+00:00
-- url     : https://prove2.me/submissions/62da2d85-6697-41a9-b399-3321742c5673

import Definitions.hex_be.hex_64.Def_ExtremalPolynomialGeometry_8ATAFT
import Theorems.hex_aa.hex_ac.Thm_ExtremalPolynomialGeometry_sq_nonneg

open ExtremalPolynomialGeometry

theorem solution
    (n S x Pn Pnm : Int) (hn : 0 ≤ n) (hS : 0 < S)
    (hx : (2 * n + 1) ^ 2 * x ^ 2 ≤ 4 * n * (n + 1) * S ^ 2) :
    let quad := (n + 1) * S * Pn ^ 2 - (2 * n + 1) * x * Pn * Pnm + n * S * Pnm ^ 2
    4 * (n + 1) * S * quad
      = (2 * (n + 1) * S * Pn - (2 * n + 1) * x * Pnm) ^ 2
        + (4 * n * (n + 1) * S ^ 2 - (2 * n + 1) ^ 2 * x ^ 2) * Pnm ^ 2 ∧
    0 ≤ quad := by
  intro quad
  have hid :
      4 * (n + 1) * S * quad
        = (2 * (n + 1) * S * Pn - (2 * n + 1) * x * Pnm) ^ 2
          + (4 * n * (n + 1) * S ^ 2 - (2 * n + 1) ^ 2 * x ^ 2) * Pnm ^ 2 := by
    grind
  have h1 := sq_nonneg (2 * (n + 1) * S * Pn - (2 * n + 1) * x * Pnm)
  have h2 : 0 ≤ (4 * n * (n + 1) * S ^ 2 - (2 * n + 1) ^ 2 * x ^ 2) * Pnm ^ 2 :=
    Int.mul_nonneg (by omega) (sq_nonneg Pnm)
  have hprod : 0 ≤ 4 * (n + 1) * S * quad := by omega
  have hcoeff : 0 < 4 * (n + 1) * S := Int.mul_pos (by omega) hS
  have hq : 0 ≤ quad := by
    by_cases hok : 0 ≤ quad
    · exact hok
    · have hpos : 0 < (4 * (n + 1) * S) * (-quad) := Int.mul_pos hcoeff (by omega)
      have hrew : (4 * (n + 1) * S) * (-quad) = -(4 * (n + 1) * S * quad) := by grind
      omega
  exact ⟨hid, hq⟩
