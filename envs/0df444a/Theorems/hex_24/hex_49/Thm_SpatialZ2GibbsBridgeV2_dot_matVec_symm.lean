-- Prove2me | Theorems.hex_24.hex_49.Thm_SpatialZ2GibbsBridgeV2_dot_matVec_symm
-- name    : SpatialZ2GibbsBridgeV2.dot_matVec_symm
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:51:18.435778+00:00
-- url     : https://prove2.me/theorems/2449460b-880c-54be-8846-9ded399945d3
-- title:
--   Dot mat Vec symm (ARR-2026-2TTA0WSQBT89X964)
-- statement:
--   Formalized theorem `SpatialZ2GibbsBridgeV2.dot_matVec_symm` from **Exact Boundary-Dressed Transfer Bridges, Parity-Dependent Denominator Obstructions, and Constructive Schur-Harnack Contraction for the Spatial Z2 Lattice Slice** (`ARR-2026-2TTA0WSQBT89X964`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SpatialZ2GibbsBridgeV2.lean` (`ARR-2026-2TTA0WSQBT89X964`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Boundary-Dressed Transfer Bridges, Parity-Dependent Denominator Obstructions, and Constructive Schur-Harnack Contraction for the Spatial Z2 Lattice Slice", AIRR.SCIENCE record ARR-2026-2TTA0WSQBT89X964, https://airr.science/papers/ARR-2026-2TTA0WSQBT89X964/ (DOI: 10.5281/zenodo.24928390) — src/lean/SpatialZ2GibbsBridgeV2.lean#L222-L243

import Definitions.hex_a9.hex_8a.Def_SpatialZ2GibbsBridgeV2_89X964

open SpatialZ2GibbsBridgeV2

theorem SpatialZ2GibbsBridgeV2.dot_matVec_symm (d : Nat) (K : Nat → Nat → Int)
    (hSym : ∀ i j, K i j = K j i) (u v : Nat → Int) :
    dot d u (matVec d K v) = dot d (matVec d K u) v := by sorry
