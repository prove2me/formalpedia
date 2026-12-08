-- Prove2me | Theorems.hex_18.hex_da.Thm_SubdivisionSNFCore_lap_prefix_equiv
-- name    : SubdivisionSNFCore.lap_prefix_equiv
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T04:42:50.638299+00:00
-- url     : https://prove2.me/theorems/18daab25-ac5a-5df3-a97f-db473ce66a1d
-- title:
--   Lap prefix equiv: 8. Equivalence of ones-prefix forms in Theorem 3.2
-- statement:
--   8. Equivalence of ones-prefix forms in Theorem 3.2
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SubdivisionSNFCore.lap_prefix_equiv` from `src/lean/SubdivisionSNFCore.lean` (`ARR-2026-6MGX6JWVA88459FE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of k-Subdivision Graphs Across Adjacency, Laplacian, and Signless Laplacian Operators", AIRR.SCIENCE record ARR-2026-6MGX6JWVA88459FE, https://airr.science/papers/ARR-2026-6MGX6JWVA88459FE/ â€” src/lean/SubdivisionSNFCore.lean#L77-L83

import Definitions.hex_81.hex_e9.Def_SubdivisionSNFCore_8459FE

open SubdivisionSNFCore

theorem SubdivisionSNFCore.lap_prefix_equiv (m r k : Nat) (hk : k >= 2) (hle : m - r <= r) (hrm : r <= m) :
    (k - 1) * m + (r - (m - r)) = (k - 2) * m + 2 * r := by sorry
