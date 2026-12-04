-- Prove2me | Theorems.hex_18.hex_00.Thm_LefebvreLemmas_ineq_lagrange_cos_sum
-- name    : LefebvreLemmas.ineq_lagrange_cos_sum
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:34:15.235474+00:00
-- url     : https://prove2.me/theorems/1800d0ca-81bb-54a6-9a62-65053e6df364
-- title:
--   Lagrange cos sum
-- statement:
--   For every real $x$ and every integer $n \ge 0$,
--   $$2\sin\frac{x}{2}\sum_{k=1}^{n} \cos(kx) = \sin\Big(\big(n+\tfrac12\big)x\Big) - \sin\frac{x}{2}.$$
--   (Lagrange's trigonometric identity; the Dirichlet kernel.)
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Lagrange's trigonometric identity (Dirichlet kernel). Classical; folklore.

import Mathlib
set_option autoImplicit false

namespace LefebvreLemmas

theorem ineq_lagrange_cos_sum (x : ℝ) (n : ℕ) :
    2 * Real.sin (x / 2) * ∑ k ∈ Finset.Icc 1 n, Real.cos (k * x) =
      Real.sin ((n + 1 / 2) * x) - Real.sin (x / 2) := by sorry

end LefebvreLemmas
