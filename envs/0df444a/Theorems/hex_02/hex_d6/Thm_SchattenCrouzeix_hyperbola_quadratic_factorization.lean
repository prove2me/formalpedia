-- Prove2me | Theorems.hex_02.hex_d6.Thm_SchattenCrouzeix_hyperbola_quadratic_factorization
-- name    : SchattenCrouzeix.hyperbola_quadratic_factorization
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:44:14.603201+00:00
-- url     : https://prove2.me/theorems/02d6d352-a3a4-5f30-b86b-1b14d01ecc07
-- title:
--   Hyperbola quadratic factorization: Theorem 3.1(c): Exact hyperbola-boundary quadratic factorization for sigma_1 <= lam = r*R
-- statement:
--   Theorem 3.1(c): Exact hyperbola-boundary quadratic factorization for sigma_1 <= lam = r*R.
--       Clearing denominators by multiplying by R^2 * (1 + r^2)^2, let:
--         L = r * R   (so L > 1),
--         A = r * (R^2 + 1)  (so a * rho = A / (R * (1 + r^2))),
--         D = 1 + r^2.
--       Then at p = r^2, the cleared quadratic Q(p) = (L^2 * D)^2 * (L^2 + p)^2?
--       More directly, for any integers L, M, r, p (representing lam, a*rho, r, p):
--       if L^4 - L^2 * M^2 * (1 + r^2)^2 + 2 * L^2 * r^2 + r^4 = 0, then
--       r^2 * (L^4 - L^2 * M^2 * (1 + p)^2 + 2 * L^2 * p + p^2)
--         = (r^2 - p) * (L^2 * (L^2 - M^2) + r^2 * (L^2 * M^2 - 1) * p).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SchattenCrouzeix.hyperbola_quadratic_factorization` from `src/lean/SchattenCrouzeixCore.lean` (`ARR-2026-0CWGGAA55A87XAZ9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Schatten-q Crouzeix Constants and the Hilbert-Schmidt Phase Transition: Universal Conformal Majorization on M_2(C), Odd-Even Clifford Parity Staircases, and Dou", AIRR.SCIENCE record ARR-2026-0CWGGAA55A87XAZ9, https://airr.science/papers/ARR-2026-0CWGGAA55A87XAZ9/ (DOI: 10.5281/zenodo.24641762) — src/lean/SchattenCrouzeixCore.lean#L124-L205

import Definitions.hex_3d.hex_bb.Def_SchattenCrouzeixCore_87XAZ9

open SchattenCrouzeix

theorem SchattenCrouzeix.hyperbola_quadratic_factorization (L M r p : Int)
    (hroot : L * L * (L * L) - L * L * (M * M) * ((1 + r * r) * (1 + r * r)) +
             2 * (L * L) * (r * r) + r * r * (r * r) = 0) :
    r * r * (L * L * (L * L) - L * L * (M * M) * ((1 + p) * (1 + p)) +
             2 * (L * L) * p + p * p) =
    (r * r - p) * (L * L * (L * L - M * M) + r * r * (L * L * (M * M) - 1) * p) := by sorry
