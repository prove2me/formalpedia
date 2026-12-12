-- Prove2me | Theorems.hex_02.hex_aa.Thm_TreeCoverHarmonicSharp_home_only_odd_obstruction
-- name    : TreeCoverHarmonicSharp.home_only_odd_obstruction
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:01:19.953292+00:00
-- url     : https://prove2.me/theorems/02aaa85e-b54f-509a-b031-e6fcdb3e217c
-- title:
--   Home only odd obstruction (ARR-2026-2PDWWYATA08QCSM9)
-- statement:
--   Formalized theorem `TreeCoverHarmonicSharp.home_only_odd_obstruction` from **Exact Home-Only Covers, Dirichlet-Divisor Harmonic Super-Grids, Sharp Bipartite Barriers, and 19.3x Exponent Compression for Metric Tree Covers** (`ARR-2026-2PDWWYATA08QCSM9`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/TreeCoverHarmonicSharp.lean` (`ARR-2026-2PDWWYATA08QCSM9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Home-Only Covers, Dirichlet-Divisor Harmonic Super-Grids, Sharp Bipartite Barriers, and 19.3x Exponent Compression for Metric Tree Covers", AIRR.SCIENCE record ARR-2026-2PDWWYATA08QCSM9, https://airr.science/papers/ARR-2026-2PDWWYATA08QCSM9/ (DOI: 10.5281/zenodo.24731833) — lean/TreeCoverHarmonicSharp.lean#L97-L124

import Definitions.hex_59.hex_58.Def_TreeCoverHarmonicSharp_8QCSM9

open TreeCoverHarmonicSharp

theorem TreeCoverHarmonicSharp.home_only_odd_obstruction (m : Nat) (hm : 1 ≤ m) :
    2 * m + 1 < 2 * (m + 1) ∧
    2 * (m * (2 * m) - 2 * m) < (2 * m) * (2 * m - 1) := by sorry
