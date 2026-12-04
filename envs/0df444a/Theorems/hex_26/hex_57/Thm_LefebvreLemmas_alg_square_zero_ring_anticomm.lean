-- Prove2me | Theorems.hex_26.hex_57.Thm_LefebvreLemmas_alg_square_zero_ring_anticomm
-- name    : LefebvreLemmas.alg_square_zero_ring_anticomm
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:33:51.110029+00:00
-- url     : https://prove2.me/theorems/26578073-113c-5ac6-9cfb-1c01adf204ff
-- title:
--   Square zero ring anticomm
-- statement:
--   Let $R$ be a (not necessarily unital) ring in which $x^2 = 0$ for every $x$. Then $R$ is
--   anticommutative, $xy = -yx$ for all $x, y$, and moreover $xyx = 0$ for all $x, y \in R$.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Folklore (standard ring-theory exercise).

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem alg_square_zero_ring_anticomm {R : Type*} [NonUnitalRing R] (h : ∀ x : R, x * x = 0) :
    (∀ x y : R, x * y = -(y * x)) ∧ (∀ x y : R, x * y * x = 0) := by sorry
end LefebvreLemmas
