-- Prove2me | Theorems.hex_34.hex_a0.Thm_LefebvreLemmas_alg_idempotent_eigenvalue
-- name    : LefebvreLemmas.alg_idempotent_eigenvalue
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:33:06.192791+00:00
-- url     : https://prove2.me/theorems/34a06820-d565-58ab-929a-f8394bd1a12b
-- title:
--   Idempotent eigenvalue
-- statement:
--   Let $K$ be a field and $A \in M_n(K)$ with $A^2 = A$. If $Av = \mu v$ for some nonzero vector
--   $v \in K^n$, then $\mu \in \{0, 1\}$: every eigenvalue of an idempotent matrix is $0$ or $1$.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Folklore (standard linear-algebra exercise on projections).

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem alg_idempotent_eigenvalue {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n K) (hA : A * A = A) (μ : K) (v : n → K) (hv : v ≠ 0)
    (hμ : A.mulVec v = μ • v) : μ = 0 ∨ μ = 1 := by sorry
end LefebvreLemmas
