-- Prove2me | Theorems.hex_20.hex_6d.Thm_CartesianChebyshevSNFCore_clique_star_div2
-- name    : CartesianChebyshevSNFCore.clique_star_div2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T12:33:41.032573+00:00
-- url     : https://prove2.me/theorems/206d0ea7-d0f6-58e0-99fb-e78832763891
-- title:
--   Clique star div2: Clique-star L(K_a [] S_m) divisibility chain step 2: (a + 1)*(a + m) divides a*(a + 1)*(a + m)
-- statement:
--   Clique-star L(K_a [] S_m) divisibility chain step 2: (a + 1)*(a + m) divides a*(a + 1)*(a + m).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CartesianChebyshevSNFCore.clique_star_div2` from `src/lean/CartesianChebyshevSNFCore.lean` (`ARR-2026-4VWXFNAN3D8TQA96`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Cartesian Graph Products: Chebyshev Path and Cycle Collapse, Star/Clique Polynomial Factorizations, Rectangular Rook's ", AIRR.SCIENCE record ARR-2026-4VWXFNAN3D8TQA96, https://airr.science/papers/ARR-2026-4VWXFNAN3D8TQA96/ â€” src/lean/CartesianChebyshevSNFCore.lean#L259-L261

import Definitions.hex_0f.hex_2b.Def_CartesianChebyshevSNFCore_8TQA96

open CartesianChebyshevSNFCore

theorem CartesianChebyshevSNFCore.clique_star_div2 (a m : Nat) : (a + 1) * (a + m) ∣ a * ((a + 1) * (a + m)) := by sorry
