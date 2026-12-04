-- Prove2me | Theorems.hex_21.hex_90.Thm_LefebvreLemmas_alg_int_poly_odd_values_no_int_root
-- name    : LefebvreLemmas.alg_int_poly_odd_values_no_int_root
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:33:28.020495+00:00
-- url     : https://prove2.me/theorems/21901398-fb16-5005-a13d-d23b4b3e4beb
-- title:
--   Int poly odd values no int root
-- statement:
--   Let $p \in \mathbb{Z}[x]$ be such that $p(0)$ and $p(1)$ are both odd. Then $p$ has no integer
--   root: $p(n) \neq 0$ for every $n \in \mathbb{Z}$. (Since $a - b \mid p(a) - p(b)$, $p(n) \equiv p(n \bmod 2) \pmod 2$.)
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Folklore (classical olympiad exercise on integer polynomials).

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem alg_int_poly_odd_values_no_int_root (p : Polynomial ℤ) (h0 : Odd (p.eval 0)) (h1 : Odd (p.eval 1)) (n : ℤ) :
    p.eval n ≠ 0 := by sorry
end LefebvreLemmas
