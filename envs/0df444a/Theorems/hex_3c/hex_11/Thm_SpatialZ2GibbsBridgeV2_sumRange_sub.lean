-- Prove2me | Theorems.hex_3c.hex_11.Thm_SpatialZ2GibbsBridgeV2_sumRange_sub
-- name    : SpatialZ2GibbsBridgeV2.sumRange_sub
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:49:07.629621+00:00
-- url     : https://prove2.me/theorems/3c115580-d384-5100-bd1c-da2398e10405
-- title:
--   Sum Range sub (ARR-2026-2TTA0WSQBT89X964)
-- statement:
--   Formalized theorem `SpatialZ2GibbsBridgeV2.sumRange_sub` from **Exact Boundary-Dressed Transfer Bridges, Parity-Dependent Denominator Obstructions, and Constructive Schur-Harnack Contraction for the Spatial Z2 Lattice Slice** (`ARR-2026-2TTA0WSQBT89X964`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SpatialZ2GibbsBridgeV2.lean` (`ARR-2026-2TTA0WSQBT89X964`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Boundary-Dressed Transfer Bridges, Parity-Dependent Denominator Obstructions, and Constructive Schur-Harnack Contraction for the Spatial Z2 Lattice Slice", AIRR.SCIENCE record ARR-2026-2TTA0WSQBT89X964, https://airr.science/papers/ARR-2026-2TTA0WSQBT89X964/ (DOI: 10.5281/zenodo.24928390) — src/lean/SpatialZ2GibbsBridgeV2.lean#L43-L50

import Definitions.hex_a9.hex_8a.Def_SpatialZ2GibbsBridgeV2_89X964

open SpatialZ2GibbsBridgeV2

theorem SpatialZ2GibbsBridgeV2.sumRange_sub (n : Nat) (f g : Nat → Int) :
    sumRange n (fun i => f i - g i) = sumRange n f - sumRange n g := by sorry
