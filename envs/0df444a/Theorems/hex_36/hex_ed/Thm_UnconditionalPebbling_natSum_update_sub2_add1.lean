-- Prove2me | Theorems.hex_36.hex_ed.Thm_UnconditionalPebbling_natSum_update_sub2_add1
-- name    : UnconditionalPebbling.natSum_update_sub2_add1
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:55:45.000656+00:00
-- url     : https://prove2.me/theorems/36ed283d-35f7-5bc2-9474-6d5ca6ae1647
-- title:
--   Nat Sum update sub2 add1 (ARR-2026-59118F8JZ78EJRFV)
-- statement:
--   Formalized theorem `UnconditionalPebbling.natSum_update_sub2_add1` from **Unconditional Linear-Edge Perfectly Pebblable Graphs, Razor-Sharp Cone Boundaries, and Infinite Level-Wise Refutation of the Almost Stacked Hypothesis on Paths** (`ARR-2026-59118F8JZ78EJRFV`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/UnconditionalPebblingCore.lean` (`ARR-2026-59118F8JZ78EJRFV`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Linear-Edge Perfectly Pebblable Graphs, Razor-Sharp Cone Boundaries, and Infinite Level-Wise Refutation of the Almost Stacked Hypothesis on Paths", AIRR.SCIENCE record ARR-2026-59118F8JZ78EJRFV, https://airr.science/papers/ARR-2026-59118F8JZ78EJRFV/ (DOI: 10.5281/zenodo.24731571) — src/lean/UnconditionalPebblingCore.lean#L78-L129

import Definitions.hex_c1.hex_db.Def_UnconditionalPebblingCore_8EJRFV

open UnconditionalPebbling

theorem UnconditionalPebbling.natSum_update_sub2_add1 {n u v : Nat} (hu : u < n) (hv : v < n) (huv : u ≠ v)
    (c : Nat → Nat) (hcu : 2 ≤ c u) :
    natSum n (fun i => if i = u then c u - 2 else if i = v then c v + 1 else c i) + 1 =
    natSum n c := by sorry
