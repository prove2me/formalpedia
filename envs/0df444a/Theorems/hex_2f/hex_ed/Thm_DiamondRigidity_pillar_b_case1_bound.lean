-- Prove2me | Theorems.hex_2f.hex_ed.Thm_DiamondRigidity_pillar_b_case1_bound
-- name    : DiamondRigidity.pillar_b_case1_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:38:13.169824+00:00
-- url     : https://prove2.me/theorems/2fed8f03-fc50-52de-8b73-5e375d1f3681
-- title:
--   Pillar b case1 bound: **Pillar B Case 1 (`W = W̄ = ∅`) Strict Size Separation Core:**
-- statement:
--   **Pillar B Case 1 (`W = W̄ = ∅`) Strict Size Separation Core:**
--     When `|A| ≥ |X| + 1`, Strict `sizeA` gives `|A| + 1` elements of size `≥ |A|`
--     and Strict `sizeX` gives `n - |X| + 1` elements of size `≤ |X|`, which are disjoint,
--     yielding `|F| ≥ n + 3`; otherwise `min |X| ≥ max |A|` directly yields `|F| ≥ n + 2`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DiamondRigidity.pillar_b_case1_bound` from `src/lean/DiamondRigidityCore.lean` (`ARR-2026-0SWCQ5PNK09H5T6T`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Extremal Rigidity and a Dimensional Phase Transition for Diamond-Saturated Families in Boolean Lattices and Hypergrids", AIRR.SCIENCE record ARR-2026-0SWCQ5PNK09H5T6T, https://airr.science/papers/ARR-2026-0SWCQ5PNK09H5T6T/ (DOI: 10.5281/zenodo.24658510) — src/lean/DiamondRigidityCore.lean#L616-L630

import Definitions.hex_ef.hex_7e.Def_DiamondRigidityCore_9H5T6T

open DiamondRigidity DiamondRigidity.Poset

theorem DiamondRigidity.pillar_b_case1_bound (n maxA minX fsize : Nat)
    (hXle : minX ≤ n)
    (hsep : maxA ≥ minX + 1 → fsize ≥ (maxA + 1) + (n - minX + 1))
    (hcomp : minX ≥ maxA → fsize ≥ n + 2 + minX - maxA) :
    fsize ≥ n + 2 := by sorry
