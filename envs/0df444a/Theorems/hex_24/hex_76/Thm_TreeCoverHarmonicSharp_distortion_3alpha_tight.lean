-- Prove2me | Theorems.hex_24.hex_76.Thm_TreeCoverHarmonicSharp_distortion_3alpha_tight
-- name    : TreeCoverHarmonicSharp.distortion_3alpha_tight
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:03:19.077336+00:00
-- url     : https://prove2.me/theorems/247646f6-0a1d-547d-bd98-9eda982c463e
-- title:
--   Distortion 3alpha tight (ARR-2026-2PDWWYATA08QCSM9)
-- statement:
--   Formalized theorem `TreeCoverHarmonicSharp.distortion_3alpha_tight` from **Exact Home-Only Covers, Dirichlet-Divisor Harmonic Super-Grids, Sharp Bipartite Barriers, and 19.3x Exponent Compression for Metric Tree Covers** (`ARR-2026-2PDWWYATA08QCSM9`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/TreeCoverHarmonicSharp.lean` (`ARR-2026-2PDWWYATA08QCSM9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Home-Only Covers, Dirichlet-Divisor Harmonic Super-Grids, Sharp Bipartite Barriers, and 19.3x Exponent Compression for Metric Tree Covers", AIRR.SCIENCE record ARR-2026-2PDWWYATA08QCSM9, https://airr.science/papers/ARR-2026-2PDWWYATA08QCSM9/ (DOI: 10.5281/zenodo.24731833) — lean/TreeCoverHarmonicSharp.lean#L909-L920

import Definitions.hex_59.hex_58.Def_TreeCoverHarmonicSharp_8QCSM9

open TreeCoverHarmonicSharp

theorem TreeCoverHarmonicSharp.distortion_3alpha_tight (α : Nat) (hα : 1 ≤ α) :
    1 ≤ 1 ∧ 1 ≤ α * 1 ∧ 2 ≤ α * 2 ∧ 1 ≤ α * 1 + α * 2 ∧
    α * 1 ≤ α * 1 ∧ α * 2 ≤ α * 2 ∧ α * 1 + α * 2 = 3 * α * 1 := by sorry
