-- Prove2me | Theorems.hex_3e.hex_c6.Thm_LefebvreLemmas_alg_trace_symmetric_mul_skew
-- name    : LefebvreLemmas.alg_trace_symmetric_mul_skew
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:33:50.87949+00:00
-- url     : https://prove2.me/theorems/3ec637f0-ec81-5bdd-8128-9854e460fcd4
-- title:
--   Trace symmetric mul skew
-- statement:
--   Let $K$ be a field with $2 \neq 0$. If $A$ is symmetric and $B$ is skew-symmetric ($A^{\mathsf T} = A$,
--   $B^{\mathsf T} = -B$), then $\operatorname{tr}(AB) = 0$: symmetric and skew-symmetric matrices are orthogonal
--   for the trace form.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Folklore (standard linear-algebra exercise).

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem alg_trace_symmetric_mul_skew {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {n : Type*} [Fintype n] (A B : Matrix n n K)
    (hA : A.transpose = A) (hB : B.transpose = -B) : (A * B).trace = 0 := by sorry
end LefebvreLemmas
