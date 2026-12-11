-- Prove2me | Theorems.hex_23.hex_e1.Thm_DiamondRigidity_gridLt_implies_sum_lt
-- name    : DiamondRigidity.gridLt_implies_sum_lt
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:39:46.555402+00:00
-- url     : https://prove2.me/theorems/23e111f8-640c-59fb-bcd4-80a71d257b9a
-- title:
--   Grid Lt implies sum lt (ARR-2026-0SWCQ5PNK09H5T6T)
-- statement:
--   Formalized theorem `DiamondRigidity.gridLt_implies_sum_lt` from **Exact Extremal Rigidity and a Dimensional Phase Transition for Diamond-Saturated Families in Boolean Lattices and Hypergrids** (`ARR-2026-0SWCQ5PNK09H5T6T`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/DiamondRigidityCore.lean` (`ARR-2026-0SWCQ5PNK09H5T6T`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Extremal Rigidity and a Dimensional Phase Transition for Diamond-Saturated Families in Boolean Lattices and Hypergrids", AIRR.SCIENCE record ARR-2026-0SWCQ5PNK09H5T6T, https://airr.science/papers/ARR-2026-0SWCQ5PNK09H5T6T/ (DOI: 10.5281/zenodo.24658510) — src/lean/DiamondRigidityCore.lean#L326-L350

import Definitions.hex_ef.hex_7e.Def_DiamondRigidityCore_9H5T6T

open DiamondRigidity DiamondRigidity.Poset

theorem DiamondRigidity.gridLt_implies_sum_lt {n : Nat} {x y : GridPt n}
    (hlt : (gridPoset n).lt x y) : sumFin n x < sumFin n y := by sorry
