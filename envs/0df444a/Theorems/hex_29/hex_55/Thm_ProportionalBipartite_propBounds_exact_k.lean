-- Prove2me | Theorems.hex_29.hex_55.Thm_ProportionalBipartite_propBounds_exact_k
-- name    : ProportionalBipartite.propBounds_exact_k
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T14:40:02.797607+00:00
-- url     : https://prove2.me/theorems/2955b897-83f0-50e1-a83c-08786dec8552
-- title:
--   Prop Bounds exact k: Exact [1, 1] proportional bounds when eta = k (k >= 1)
-- statement:
--   Exact [1, 1] proportional bounds when eta = k (k >= 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ProportionalBipartite.propBounds_exact_k` from `src/lean/ProportionalBipartiteCore.lean` (`ARR-2026-4ZFPQVH4AF96180M`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Equal-2-Valuation Pinch Obstructions and Sharp Alternating-Shift Upper Bounds for the Proportional Choice Number of Complete Bipartite Graphs", AIRR.SCIENCE record ARR-2026-4ZFPQVH4AF96180M, https://airr.science/papers/ARR-2026-4ZFPQVH4AF96180M/ (DOI: 10.5281/zenodo.24731671) â€” src/lean/ProportionalBipartiteCore.lean#L54-L68

import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams

theorem ProportionalBipartite.propBounds_exact_k {k : Nat} (hk : 1 ≤ k) :
    propLower k k = 1 ∧ propUpper k k = 1 := by sorry
