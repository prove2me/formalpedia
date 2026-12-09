-- Prove2me | Theorems.hex_35.hex_11.Thm_ProportionalBipartite_propBounds_lt_k
-- name    : ProportionalBipartite.propBounds_lt_k
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T14:40:14.623427+00:00
-- url     : https://prove2.me/theorems/351172fa-1e74-5259-93fc-7e4b04fc2bf0
-- title:
--   Prop Bounds lt k: Exact [0, 1] proportional bounds when 1 <= eta < k
-- statement:
--   Exact [0, 1] proportional bounds when 1 <= eta < k.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ProportionalBipartite.propBounds_lt_k` from `src/lean/ProportionalBipartiteCore.lean` (`ARR-2026-4ZFPQVH4AF96180M`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Equal-2-Valuation Pinch Obstructions and Sharp Alternating-Shift Upper Bounds for the Proportional Choice Number of Complete Bipartite Graphs", AIRR.SCIENCE record ARR-2026-4ZFPQVH4AF96180M, https://airr.science/papers/ARR-2026-4ZFPQVH4AF96180M/ (DOI: 10.5281/zenodo.24731671) â€” src/lean/ProportionalBipartiteCore.lean#L88-L102

import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams

theorem ProportionalBipartite.propBounds_lt_k {eta k : Nat} (hk : 1 ≤ k) (hpos : 1 ≤ eta) (hlt : eta < k) :
    propLower eta k = 0 ∧ propUpper eta k = 1 := by sorry
