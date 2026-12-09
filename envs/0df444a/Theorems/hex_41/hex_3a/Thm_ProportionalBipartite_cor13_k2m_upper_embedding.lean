-- Prove2me | Theorems.hex_41.hex_3a.Thm_ProportionalBipartite_cor13_k2m_upper_embedding
-- name    : ProportionalBipartite.cor13_k2m_upper_embedding
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T14:39:26.399395+00:00
-- url     : https://prove2.me/theorems/413a41ff-197c-5a68-996c-b2a8c6fb4ee7
-- title:
--   Cor13 k2m upper embedding: For every `m >= 2`, `k = 2 + m / 2` satisfies `k >= 3` and `m <= 2k - 3`
-- statement:
--   For every `m >= 2`, `k = 2 + m / 2` satisfies `k >= 3` and `m <= 2k - 3`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ProportionalBipartite.cor13_k2m_upper_embedding` from `src/lean/ProportionalBipartiteCore.lean` (`ARR-2026-4ZFPQVH4AF96180M`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Equal-2-Valuation Pinch Obstructions and Sharp Alternating-Shift Upper Bounds for the Proportional Choice Number of Complete Bipartite Graphs", AIRR.SCIENCE record ARR-2026-4ZFPQVH4AF96180M, https://airr.science/papers/ARR-2026-4ZFPQVH4AF96180M/ (DOI: 10.5281/zenodo.24731671) â€” src/lean/ProportionalBipartiteCore.lean#L358-L361

import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams

theorem ProportionalBipartite.cor13_k2m_upper_embedding (m : Nat) (hm : 2 ≤ m) :
    3 ≤ 2 + m / 2 ∧ m ≤ 2 * (2 + m / 2) - 3 := by sorry
