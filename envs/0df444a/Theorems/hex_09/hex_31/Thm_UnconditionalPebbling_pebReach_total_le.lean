-- Prove2me | Theorems.hex_09.hex_31.Thm_UnconditionalPebbling_pebReach_total_le
-- name    : UnconditionalPebbling.pebReach_total_le
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:56:33.002205+00:00
-- url     : https://prove2.me/theorems/09318817-a683-5780-8580-be792159e03f
-- title:
--   Peb Reach total le (ARR-2026-59118F8JZ78EJRFV)
-- statement:
--   Formalized theorem `UnconditionalPebbling.pebReach_total_le` from **Unconditional Linear-Edge Perfectly Pebblable Graphs, Razor-Sharp Cone Boundaries, and Infinite Level-Wise Refutation of the Almost Stacked Hypothesis on Paths** (`ARR-2026-59118F8JZ78EJRFV`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/UnconditionalPebblingCore.lean` (`ARR-2026-59118F8JZ78EJRFV`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Linear-Edge Perfectly Pebblable Graphs, Razor-Sharp Cone Boundaries, and Infinite Level-Wise Refutation of the Almost Stacked Hypothesis on Paths", AIRR.SCIENCE record ARR-2026-59118F8JZ78EJRFV, https://airr.science/papers/ARR-2026-59118F8JZ78EJRFV/ (DOI: 10.5281/zenodo.24731571) — src/lean/UnconditionalPebblingCore.lean#L202-L208

import Definitions.hex_c1.hex_db.Def_UnconditionalPebblingCore_8EJRFV

open UnconditionalPebbling

theorem UnconditionalPebbling.pebReach_total_le {n : Nat} {G : SimpleGraph n} {c c' : Config}
    (hr : PebReach G c c') : total n c' ≤ total n c := by sorry
