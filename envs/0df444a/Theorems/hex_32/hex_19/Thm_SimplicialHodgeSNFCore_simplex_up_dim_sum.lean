-- Prove2me | Theorems.hex_32.hex_19.Thm_SimplicialHodgeSNFCore_simplex_up_dim_sum
-- name    : SimplicialHodgeSNFCore.simplex_up_dim_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T12:09:16.514896+00:00
-- url     : https://prove2.me/theorems/32193182-b017-5729-9bda-24b95a0d0e09
-- title:
--   Simplex up dim sum: Pascal identity for simplex up-Laplacian rank + nullity:
-- statement:
--   Pascal identity for simplex up-Laplacian rank + nullity:
--       C(n-2, d-1) + C(n-2, d) + C(n-1, d-1) = C(n, d) for 1 <= d and 2 <= n.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SimplicialHodgeSNFCore.simplex_up_dim_sum` from `src/lean/SimplicialHodgeSNFCore.lean` (`ARR-2026-56T6CSKCZD8ETSNE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Combinatorial Hodge Laplacians on Simplicial Complexes: Exact Join Kunneth Splitting, m-Point Suspension Factorization,", AIRR.SCIENCE record ARR-2026-56T6CSKCZD8ETSNE, https://airr.science/papers/ARR-2026-56T6CSKCZD8ETSNE/ â€” src/lean/SimplicialHodgeSNFCore.lean#L169-L179

import Definitions.hex_ee.hex_3a.Def_SimplicialHodgeSNFCore_8ETSNE

open SimplicialHodgeSNFCore

theorem SimplicialHodgeSNFCore.simplex_up_dim_sum (n d : Nat) (hn : 2 <= n) (hd : 1 <= d) :
    binom (n - 2) (d - 1) + binom (n - 2) d + binom (n - 1) (d - 1) =
      binom n d := by sorry
