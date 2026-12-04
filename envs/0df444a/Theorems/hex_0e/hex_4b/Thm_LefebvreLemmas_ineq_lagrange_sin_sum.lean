-- Prove2me | Theorems.hex_0e.hex_4b.Thm_LefebvreLemmas_ineq_lagrange_sin_sum
-- name    : LefebvreLemmas.ineq_lagrange_sin_sum
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:34:15.81991+00:00
-- url     : https://prove2.me/theorems/0e4b4de5-42c2-5e72-9e98-10fe3c7e7a3f
-- title:
--   Lagrange sin sum
-- statement:
--   For every real $x$ and every integer $n \ge 0$,
--   $$2\sin\frac{x}{2}\sum_{k=1}^{n} \sin(kx) = \cos\frac{x}{2} - \cos\Big(\big(n+\tfrac12\big)x\Big).$$
--   (Lagrange's trigonometric identity for sines; the conjugate Dirichlet kernel.)
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Lagrange's trigonometric identity (sine version). Classical; folklore.

import Mathlib
set_option autoImplicit false

namespace LefebvreLemmas

theorem ineq_lagrange_sin_sum (x : ℝ) (n : ℕ) :
    2 * Real.sin (x / 2) * ∑ k ∈ Finset.Icc 1 n, Real.sin (k * x) =
      Real.cos (x / 2) - Real.cos ((n + 1 / 2) * x) := by sorry

end LefebvreLemmas
