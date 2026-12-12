-- Prove2me | solution 1 for NoncommutativeTraceGeometry.vector_kantorovich_quadratic_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:16:02.381526+00:00
-- url     : https://prove2.me/submissions/12292209-78e7-4b23-aa26-fa8710a20895

import Definitions.hex_c9.hex_1f.Def_NoncommutativeTraceGeometry_8QS8D2
import Theorems.hex_5d.hex_ad.Thm_NoncommutativeTraceGeometry_sq_nonneg

open NoncommutativeTraceGeometry

theorem solution
    (m M s mu v2 : Int) (hm : 0 < m) (hM : m ≤ M) (hs : 0 ≤ s)
    (hquad : v2 ≤ (m + M) * mu - m * M * s) :
    4 * m * M * s * v2 ≤ (m + M) ^ 2 * mu ^ 2 := by
  have hsq : 0 ≤ ((m + M) * mu - 2 * m * M * s) ^ 2 := sq_nonneg ((m + M) * mu - 2 * m * M * s)
  have hid :
      (m + M) ^ 2 * mu ^ 2 - 4 * m * M * s * ((m + M) * mu - m * M * s)
        = ((m + M) * mu - 2 * m * M * s) ^ 2 := by
    grind
  have hcoeff : 0 ≤ 4 * m * M * s := by
    have h1 : 0 < m * M := Int.mul_pos hm (by omega)
    have h2 : 0 ≤ (m * M) * s := Int.mul_nonneg (by omega) hs
    have h3 : 4 * m * M * s = 4 * ((m * M) * s) := by grind
    omega
  have hmul : 4 * m * M * s * v2 ≤ 4 * m * M * s * ((m + M) * mu - m * M * s) :=
    Int.mul_le_mul_of_nonneg_left hquad hcoeff
  omega
