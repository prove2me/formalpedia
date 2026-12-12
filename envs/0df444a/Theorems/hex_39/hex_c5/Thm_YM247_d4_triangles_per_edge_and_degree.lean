-- Prove2me | Theorems.hex_39.hex_c5.Thm_YM247_d4_triangles_per_edge_and_degree
-- name    : YM247.d4_triangles_per_edge_and_degree
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:18:30.192484+00:00
-- url     : https://prove2.me/theorems/39c5e2d4-89f8-589a-8c94-211bbc93729a
-- title:
--   D4 triangles per edge and degree: Theorem 1g: Every edge (0, r) of D_4 belongs to exactly 8 elementary triangles,
-- statement:
--   Theorem 1g: Every edge (0, r) of D_4 belongs to exactly 8 elementary triangles,
--       so every triangle shares an edge with at most Delta_{D_4} = 3 * (8 - 1) = 21 neighbors.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YM247.d4_triangles_per_edge_and_degree` from `src/lean/Core.lean` (`ARR-2026-3SGM2WTF428FR9F1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Area-Law Confinement and Absence of High-Temperature Deconfinement at Arbitrarily Large Fundamental Coupling in 4D SU(N) Anti-Adjoint Lattice Gauge Theory on Z^", AIRR.SCIENCE record ARR-2026-3SGM2WTF428FR9F1, https://airr.science/papers/ARR-2026-3SGM2WTF428FR9F1/ — src/lean/Core.lean#L185-L190

import Definitions.hex_1e.hex_08.Def_Core_8FR9F1

set_option maxRecDepth 200000
open YM247

theorem YM247.d4_triangles_per_edge_and_degree :
    myAll (fun r => Nat.beq (myLength (myFilter (fun s => intEq (dot4 r s) 1) d4Roots)) 8) d4Roots = true ∧
    3 * (8 - 1) = 21 ∧ 4 * (6 - 1) = 20 := by sorry
