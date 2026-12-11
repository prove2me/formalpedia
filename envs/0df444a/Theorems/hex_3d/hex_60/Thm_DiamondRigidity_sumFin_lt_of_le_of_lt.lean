-- Prove2me | Theorems.hex_3d.hex_60.Thm_DiamondRigidity_sumFin_lt_of_le_of_lt
-- name    : DiamondRigidity.sumFin_lt_of_le_of_lt
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:39:34.164997+00:00
-- url     : https://prove2.me/theorems/3d60d992-39bc-51b1-af1d-51e985a9b52f
-- title:
--   Sum Fin lt of le of lt (ARR-2026-0SWCQ5PNK09H5T6T)
-- statement:
--   Formalized theorem `DiamondRigidity.sumFin_lt_of_le_of_lt` from **Exact Extremal Rigidity and a Dimensional Phase Transition for Diamond-Saturated Families in Boolean Lattices and Hypergrids** (`ARR-2026-0SWCQ5PNK09H5T6T`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/DiamondRigidityCore.lean` (`ARR-2026-0SWCQ5PNK09H5T6T`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Extremal Rigidity and a Dimensional Phase Transition for Diamond-Saturated Families in Boolean Lattices and Hypergrids", AIRR.SCIENCE record ARR-2026-0SWCQ5PNK09H5T6T, https://airr.science/papers/ARR-2026-0SWCQ5PNK09H5T6T/ (DOI: 10.5281/zenodo.24658510) — src/lean/DiamondRigidityCore.lean#L304-L324

import Definitions.hex_ef.hex_7e.Def_DiamondRigidityCore_9H5T6T

open DiamondRigidity DiamondRigidity.Poset

theorem DiamondRigidity.sumFin_lt_of_le_of_lt : ∀ {n : Nat} {f g : Fin n → Nat},
    (∀ i, f i ≤ g i) → (∃ i, f i < g i) → sumFin n f < sumFin n g := by sorry
