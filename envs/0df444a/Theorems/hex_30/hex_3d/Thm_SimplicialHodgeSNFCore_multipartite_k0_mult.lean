-- Prove2me | Theorems.hex_30.hex_3d.Thm_SimplicialHodgeSNFCore_multipartite_k0_mult
-- name    : SimplicialHodgeSNFCore.multipartite_k0_mult
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T12:07:44.292217+00:00
-- url     : https://prove2.me/theorems/303d261d-3e2d-58cc-ac76-d3417f55d907
-- title:
--   Multipartite k0 mult: Dimension k=0 multiplicity sum for balanced K_{m^r} (m >= 2): r + r*(m-2) + r = r*m
-- statement:
--   Dimension k=0 multiplicity sum for balanced K_{m^r} (m >= 2): r + r*(m-2) + r = r*m.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SimplicialHodgeSNFCore.multipartite_k0_mult` from `src/lean/SimplicialHodgeSNFCore.lean` (`ARR-2026-56T6CSKCZD8ETSNE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Combinatorial Hodge Laplacians on Simplicial Complexes: Exact Join Kunneth Splitting, m-Point Suspension Factorization,", AIRR.SCIENCE record ARR-2026-56T6CSKCZD8ETSNE, https://airr.science/papers/ARR-2026-56T6CSKCZD8ETSNE/ â€” src/lean/SimplicialHodgeSNFCore.lean#L50-L56

import Definitions.hex_ee.hex_3a.Def_SimplicialHodgeSNFCore_8ETSNE

open SimplicialHodgeSNFCore

theorem SimplicialHodgeSNFCore.multipartite_k0_mult (r m : Nat) (hm : 2 <= m) :
    r + r * (m - 2) + r = r * m := by sorry
