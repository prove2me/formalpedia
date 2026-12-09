-- Prove2me | Theorems.hex_24.hex_79.Thm_ProportionalBipartite_k_mul_propLower_le_eta
-- name    : ProportionalBipartite.k_mul_propLower_le_eta
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T14:37:55.811531+00:00
-- url     : https://prove2.me/theorems/24798399-7f7f-5d0b-8e7d-06caee0165a8
-- title:
--   K mul prop Lower le eta: Exact demand inequality `k * propLower eta k <= eta` (core of Condition L bound)
-- statement:
--   Exact demand inequality `k * propLower eta k <= eta` (core of Condition L bound).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ProportionalBipartite.k_mul_propLower_le_eta` from `src/lean/ProportionalBipartiteCore.lean` (`ARR-2026-4ZFPQVH4AF96180M`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Equal-2-Valuation Pinch Obstructions and Sharp Alternating-Shift Upper Bounds for the Proportional Choice Number of Complete Bipartite Graphs", AIRR.SCIENCE record ARR-2026-4ZFPQVH4AF96180M, https://airr.science/papers/ARR-2026-4ZFPQVH4AF96180M/ (DOI: 10.5281/zenodo.24731671) â€” src/lean/ProportionalBipartiteCore.lean#L112-L116

import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams

theorem ProportionalBipartite.k_mul_propLower_le_eta (eta k : Nat) :
    k * propLower eta k ≤ eta := by sorry
