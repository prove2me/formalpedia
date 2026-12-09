-- Prove2me | Theorems.hex_38.hex_ef.Thm_CartesianChebyshevSNFCore_clique_star_lap_mult_sum
-- name    : CartesianChebyshevSNFCore.clique_star_lap_mult_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T12:33:28.796093+00:00
-- url     : https://prove2.me/theorems/38ef3621-f9c0-5548-aa53-fe3a0f35da85
-- title:
--   Clique star lap mult sum: Clique-star L(K_a [] S_m) multiplicity sum for a >= 2, m >= 3:
-- statement:
--   Clique-star L(K_a [] S_m) multiplicity sum for a >= 2, m >= 3:
--       (2*a + m - 3) + (m - 3)*(a - 1) + 1 + (a - 2) + 1 = m * a.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CartesianChebyshevSNFCore.clique_star_lap_mult_sum` from `src/lean/CartesianChebyshevSNFCore.lean` (`ARR-2026-4VWXFNAN3D8TQA96`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Cartesian Graph Products: Chebyshev Path and Cycle Collapse, Star/Clique Polynomial Factorizations, Rectangular Rook's ", AIRR.SCIENCE record ARR-2026-4VWXFNAN3D8TQA96, https://airr.science/papers/ARR-2026-4VWXFNAN3D8TQA96/ â€” src/lean/CartesianChebyshevSNFCore.lean#L241-L253

import Definitions.hex_0f.hex_2b.Def_CartesianChebyshevSNFCore_8TQA96

open CartesianChebyshevSNFCore

theorem CartesianChebyshevSNFCore.clique_star_lap_mult_sum (a m : Nat) (ha : 2 <= a) (hm : 3 <= m) :
    (2 * a + m - 3) + (m - 3) * (a - 1) + 1 + (a - 2) + 1 = m * a := by sorry
