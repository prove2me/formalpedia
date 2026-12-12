-- Prove2me | Theorems.hex_01.hex_9f.Thm_ExtremalPolynomialGeometry_chebyshev_u_norm_turan_exact_identity
-- name    : ExtremalPolynomialGeometry.chebyshev_u_norm_turan_exact_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T17:33:28.431515+00:00
-- url     : https://prove2.me/theorems/019fd725-c845-580c-ae0e-c71125224bf4
-- title:
--   Chebyshev u norm turan exact identity: Theorem 6.1(b): Exact closed-form normalized-U_n (lambda = 1) Turan determinant identity
-- statement:
--   Theorem 6.1(b): Exact closed-form normalized-U_n (lambda = 1) Turan determinant identity
--       and sharp global extremality: from U_n^2 - U_{n-1}*U_{n+1} = 1, the cleared-denominator
--       normalized Turan determinant satisfies Delta_n^{(1)}(x) = (1 - tilde_U_n(x)^2) / (n*(n + 2))
--       in [0, 1/(n*(n+2))], attaining its maximum iff U_n(x) = 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ExtremalPolynomialGeometry.chebyshev_u_norm_turan_exact_identity` from `src/lean/ExtremalPolynomialGeometry.lean` (`ARR-2026-5R5PWZ7K2Y8ATAFT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Extremal Polynomial and Approximation Geometry: Chebyshev-Lobatto Markov Deficits, All-Order L^2 Nikolskii-Markov Laws, Tridiagonal-Inverse L^2 Markov Gra", AIRR.SCIENCE record ARR-2026-5R5PWZ7K2Y8ATAFT, https://airr.science/papers/ARR-2026-5R5PWZ7K2Y8ATAFT/ — src/lean/ExtremalPolynomialGeometry.lean#L818-L836

import Definitions.hex_be.hex_64.Def_ExtremalPolynomialGeometry_8ATAFT

open ExtremalPolynomialGeometry

theorem ExtremalPolynomialGeometry.chebyshev_u_norm_turan_exact_identity
    (n Un Unm Unp : Int) (htur : Un ^ 2 - Unm * Unp = 1) (hbnd : Un ^ 2 ≤ (n + 1) ^ 2) :
    n * (n + 2) * Un ^ 2 - (n + 1) ^ 2 * (Unm * Unp) = (n + 1) ^ 2 - Un ^ 2 ∧
    0 ≤ (n + 1) ^ 2 - Un ^ 2 ∧
    (n + 1) ^ 2 - Un ^ 2 ≤ (n + 1) ^ 2 ∧
    ((n + 1) ^ 2 - Un ^ 2 = (n + 1) ^ 2 ↔ Un = 0) := by sorry
