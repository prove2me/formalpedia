-- Prove2me | Theorems.hex_32.hex_bd.Thm_LefebvreLemmas_geo_altitudes_concurrent
-- name    : LefebvreLemmas.geo_altitudes_concurrent
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:35:58.253545+00:00
-- url     : https://prove2.me/theorems/32bdd9a7-884f-56f5-a600-38c9a54786e2
-- title:
--   Altitudes concurrent
-- statement:
--   Let $a,b,c,h$ be points of a real inner product space. If $\langle h-a,\,b-c\rangle=0$ and $\langle h-b,\,c-a\rangle=0$, then $\langle h-c,\,a-b\rangle=0$. Hence the three altitudes of a triangle are concurrent (at the orthocenter). This follows from the identity $\langle h-a,b-c\rangle+\langle h-b,c-a\rangle+\langle h-c,a-b\rangle=0$.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original formalization; folklore (concurrency of the altitudes via Euler's four-point identity).

import Mathlib

set_option autoImplicit false

open scoped RealInnerProductSpace

universe u

namespace LefebvreLemmas

/-- Concurrency of the altitudes: in a real inner product space, if `H - A ⟂ B - C` and `H - B ⟂ C - A`, then `H - C ⟂ A - B` (Euler's four-point relation). -/
theorem geo_altitudes_concurrent {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a b c h : E) (ha : ⟪h - a, b - c⟫ = 0) (hb : ⟪h - b, c - a⟫ = 0) :
    ⟪h - c, a - b⟫ = 0 := by
  sorry

end LefebvreLemmas
