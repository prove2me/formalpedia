-- Prove2me | Theorems.hex_40.hex_4f.Thm_CartesianChebyshevSNFCore_grid_nullity_bound
-- name    : CartesianChebyshevSNFCore.grid_nullity_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T12:33:46.811682+00:00
-- url     : https://prove2.me/theorems/404fa53f-7500-5118-a307-e29d8a8e3b3f
-- title:
--   Grid nullity bound: Grid adjacency nullity upper bound: gcd(a + 1, b + 1) - 1 <= min(a, b)
-- statement:
--   Grid adjacency nullity upper bound: gcd(a + 1, b + 1) - 1 <= min(a, b).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CartesianChebyshevSNFCore.grid_nullity_bound` from `src/lean/CartesianChebyshevSNFCore.lean` (`ARR-2026-4VWXFNAN3D8TQA96`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Cartesian Graph Products: Chebyshev Path and Cycle Collapse, Star/Clique Polynomial Factorizations, Rectangular Rook's ", AIRR.SCIENCE record ARR-2026-4VWXFNAN3D8TQA96, https://airr.science/papers/ARR-2026-4VWXFNAN3D8TQA96/ â€” src/lean/CartesianChebyshevSNFCore.lean#L263-L268

import Definitions.hex_0f.hex_2b.Def_CartesianChebyshevSNFCore_8TQA96

open CartesianChebyshevSNFCore

theorem CartesianChebyshevSNFCore.grid_nullity_bound (a b : Nat) :
    Nat.gcd (a + 1) (b + 1) - 1 <= min a b := by sorry
