-- Prove2me | Theorems.hex_04.hex_5d.Thm_DiamondRigidity_singleton_branch_quadratic_bound
-- name    : DiamondRigidity.singleton_branch_quadratic_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:38:28.134698+00:00
-- url     : https://prove2.me/theorems/045d9dd0-57c5-5499-98f3-dc680550b2f7
-- title:
--   Singleton branch quadratic bound: **Theorem 1.3 Quadratic Stability Core (`r₁ ≥ 2` Singleton Children):**
-- statement:
--   **Theorem 1.3 Quadratic Stability Core (`r₁ ≥ 2` Singleton Children):**
--     For `2 ≤ r₁ ≤ n - 1`, `1 + r₁ * (n - r₁ + 1) ≥ 2 * n - 1`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DiamondRigidity.singleton_branch_quadratic_bound` from `src/lean/DiamondRigidityCore.lean` (`ARR-2026-0SWCQ5PNK09H5T6T`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Extremal Rigidity and a Dimensional Phase Transition for Diamond-Saturated Families in Boolean Lattices and Hypergrids", AIRR.SCIENCE record ARR-2026-0SWCQ5PNK09H5T6T, https://airr.science/papers/ARR-2026-0SWCQ5PNK09H5T6T/ (DOI: 10.5281/zenodo.24658510) — src/lean/DiamondRigidityCore.lean#L666-L687

import Definitions.hex_ef.hex_7e.Def_DiamondRigidityCore_9H5T6T

open DiamondRigidity DiamondRigidity.Poset

theorem DiamondRigidity.singleton_branch_quadratic_bound (n r1 : Nat)
    (hr1_lo : 2 ≤ r1) (hr1_hi : r1 + 1 ≤ n) :
    1 + r1 * (n - r1 + 1) ≥ 2 * n - 1 := by sorry
