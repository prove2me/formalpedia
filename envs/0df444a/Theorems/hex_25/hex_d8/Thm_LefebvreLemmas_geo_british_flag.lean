-- Prove2me | Theorems.hex_25.hex_d8.Thm_LefebvreLemmas_geo_british_flag
-- name    : LefebvreLemmas.geo_british_flag
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:35:58.51207+00:00
-- url     : https://prove2.me/theorems/25d83879-923d-5d8f-a614-b25c4f1ac1b1
-- title:
--   British flag
-- statement:
--   Let $a,b,c,d$ be points of a real inner product space forming a rectangle, i.e. $a+c=b+d$ and $\langle a-b,\,c-b\rangle=0$. Then for every point $x$,
--   $$\|x-a\|^2+\|x-c\|^2=\|x-b\|^2+\|x-d\|^2 .$$
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original formalization; folklore (British flag theorem).

import Mathlib

set_option autoImplicit false

open scoped RealInnerProductSpace

universe u

namespace LefebvreLemmas

/-- British flag theorem: if `ABCD` is a rectangle (`A + C = B + D` and `⟪A - B, C - B⟫ = 0`) in a real inner product space, then `PA² + PC² = PB² + PD²` for every point `P`. -/
theorem geo_british_flag {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a b c d x : E) (hpar : a + c = b + d) (hperp : ⟪a - b, c - b⟫ = 0) :
    ‖x - a‖ ^ 2 + ‖x - c‖ ^ 2 = ‖x - b‖ ^ 2 + ‖x - d‖ ^ 2 := by
  sorry

end LefebvreLemmas
