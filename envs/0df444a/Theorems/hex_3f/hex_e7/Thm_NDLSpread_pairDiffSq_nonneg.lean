-- Prove2me | Theorems.hex_3f.hex_e7.Thm_NDLSpread_pairDiffSq_nonneg
-- name    : NDLSpread.pairDiffSq_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T14:15:11.016961+00:00
-- url     : https://prove2.me/theorems/3fe77778-2964-540a-b792-8c64a34abd10
-- title:
--   Pair Diff Sq nonneg (ARR-2026-3WRZAWK3GB931ARP)
-- statement:
--   Formalized theorem `NDLSpread.pairDiffSq_nonneg` from **Exact Universal Spectral Spread 1/2 for Diameter-2 Graphs, Spectral Concentration Circles, and Ky Fan Partial-Sum Laws for the Normalized Distance Laplacian** (`ARR-2026-3WRZAWK3GB931ARP`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/NDLSpreadAndKyFanCore.lean` (`ARR-2026-3WRZAWK3GB931ARP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Universal Spectral Spread 1/2 for Diameter-2 Graphs, Spectral Concentration Circles, and Ky Fan Partial-Sum Laws for the Normalized Distance Laplacian", AIRR.SCIENCE record ARR-2026-3WRZAWK3GB931ARP, https://airr.science/papers/ARR-2026-3WRZAWK3GB931ARP/ (DOI: 10.5281/zenodo.24731652) â€” src/lean/NDLSpreadAndKyFanCore.lean#L359-L364

import Definitions.hex_93.hex_38.Def_NDLSpreadAndKyFanCore_931ARP

open NDLSpread

theorem NDLSpread.pairDiffSq_nonneg (xs ys : List Int) : 0 ≤ pairDiffSq xs ys := by sorry
