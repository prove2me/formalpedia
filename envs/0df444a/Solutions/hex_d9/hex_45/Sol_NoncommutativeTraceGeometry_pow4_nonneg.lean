-- Prove2me | solution 1 for NoncommutativeTraceGeometry.pow4_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:15:29.208343+00:00
-- url     : https://prove2.me/submissions/afef4d21-8bac-4674-8103-f4935dc84d97

import Definitions.hex_c9.hex_1f.Def_NoncommutativeTraceGeometry_8QS8D2
import Theorems.hex_5d.hex_ad.Thm_NoncommutativeTraceGeometry_sq_nonneg

open NoncommutativeTraceGeometry

theorem solution (a : Int) : 0 ≤ a ^ 4 := by
  have h : a ^ 4 = (a ^ 2) ^ 2 := by grind
  rw [h]
  exact sq_nonneg (a ^ 2)
