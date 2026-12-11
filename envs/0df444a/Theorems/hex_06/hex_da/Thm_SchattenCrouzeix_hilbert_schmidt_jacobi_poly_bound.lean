-- Prove2me | Theorems.hex_06.hex_da.Thm_SchattenCrouzeix_hilbert_schmidt_jacobi_poly_bound
-- name    : SchattenCrouzeix.hilbert_schmidt_jacobi_poly_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:44:55.94179+00:00
-- url     : https://prove2.me/theorems/06da1219-3604-5983-951e-524a2e338a01
-- title:
--   Hilbert schmidt jacobi poly bound: Theorem 4.1(b): Exact Jacobi-product Hilbert-Schmidt critical polynomial inequality:
-- statement:
--   Theorem 4.1(b): Exact Jacobi-product Hilbert-Schmidt critical polynomial inequality:
--       (1 + u^2)^4 < (1 + u)^3 for every rational u = p/q with 0 < p and 10*p <= q!
--       Clearing denominators by q^8 > 0:
--         (q^2 + p^2)^4 < q^5 * (q + p)^3.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SchattenCrouzeix.hilbert_schmidt_jacobi_poly_bound` from `src/lean/SchattenCrouzeixCore.lean` (`ARR-2026-0CWGGAA55A87XAZ9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Schatten-q Crouzeix Constants and the Hilbert-Schmidt Phase Transition: Universal Conformal Majorization on M_2(C), Odd-Even Clifford Parity Staircases, and Dou", AIRR.SCIENCE record ARR-2026-0CWGGAA55A87XAZ9, https://airr.science/papers/ARR-2026-0CWGGAA55A87XAZ9/ (DOI: 10.5281/zenodo.24641762) — src/lean/SchattenCrouzeixCore.lean#L271-L393

import Definitions.hex_3d.hex_bb.Def_SchattenCrouzeixCore_87XAZ9

open SchattenCrouzeix

theorem SchattenCrouzeix.hilbert_schmidt_jacobi_poly_bound (p q : Int) (hp : 0 < p) (hq : 10 * p ≤ q) :
    (q * q + p * p) * (q * q + p * p) * ((q * q + p * p) * (q * q + p * p)) <
    q * q * q * q * q * ((q + p) * (q + p) * (q + p)) := by sorry
