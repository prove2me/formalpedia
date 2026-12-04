-- Prove2me | Theorems.hex_22.hex_b1.Thm_LefebvreLemmas_geo_euler_quadrilateral
-- name    : LefebvreLemmas.geo_euler_quadrilateral
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:36:01.603858+00:00
-- url     : https://prove2.me/theorems/22b1da5c-1254-56f7-90d7-0aecbd4ce996
-- title:
--   Euler quadrilateral
-- statement:
--   For any four points $a,b,c,d$ of a real inner product space, with $m=\tfrac12(a+c)$ and $m'=\tfrac12(b+d)$ the midpoints of the diagonals,
--   $$\|a-b\|^2+\|b-c\|^2+\|c-d\|^2+\|d-a\|^2=\|a-c\|^2+\|b-d\|^2+4\|m-m'\|^2 .$$
--   The quadrilateral is a parallelogram exactly when the last term vanishes (parallelogram law).
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original formalization; folklore (Euler's quadrilateral theorem).

import Mathlib

set_option autoImplicit false

open scoped RealInnerProductSpace

universe u

namespace LefebvreLemmas

/-- Euler's quadrilateral theorem: in a real inner product space, `AB² + BC² + CD² + DA² = AC² + BD² + 4 MN²`, where `M`, `N` are the midpoints of the diagonals `AC` and `BD`. -/
theorem geo_euler_quadrilateral {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a b c d : E) :
    ‖a - b‖ ^ 2 + ‖b - c‖ ^ 2 + ‖c - d‖ ^ 2 + ‖d - a‖ ^ 2 =
      ‖a - c‖ ^ 2 + ‖b - d‖ ^ 2 + 4 * ‖midpoint ℝ a c - midpoint ℝ b d‖ ^ 2 := by
  sorry

end LefebvreLemmas
