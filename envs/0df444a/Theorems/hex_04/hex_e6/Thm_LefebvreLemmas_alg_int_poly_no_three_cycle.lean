-- Prove2me | Theorems.hex_04.hex_e6.Thm_LefebvreLemmas_alg_int_poly_no_three_cycle
-- name    : LefebvreLemmas.alg_int_poly_no_three_cycle
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:33:27.142361+00:00
-- url     : https://prove2.me/theorems/04e640dd-bc2b-583c-91fc-191af5590782
-- title:
--   Int poly no three cycle
-- statement:
--   Let $a, b, c$ be three distinct integers and $p \in \mathbb{Z}[x]$. It is impossible that
--   $p(a) = b$, $p(b) = c$ and $p(c) = a$. (Since $a - b \mid p(a) - p(b)$, the three differences divide each other
--   cyclically, so they have equal absolute value, which contradicts $(a-b)+(b-c)+(c-a) = 0$.)
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   USAMO 1974, Problem 1.

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem alg_int_poly_no_three_cycle (p : Polynomial ℤ) (a b c : ℤ) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (h1 : p.eval a = b) (h2 : p.eval b = c) : p.eval c ≠ a := by sorry
end LefebvreLemmas
