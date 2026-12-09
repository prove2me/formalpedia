-- Prove2me | Theorems.hex_05.hex_9a.Thm_ProportionalBipartite_PinchParams_k_sub_q_eq
-- name    : ProportionalBipartite.PinchParams.k_sub_q_eq
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T14:40:45.181272+00:00
-- url     : https://prove2.me/theorems/059a1311-b39d-5b85-9009-0852a2db7f45
-- title:
--   K sub q eq (ARR-2026-4ZFPQVH4AF96180M)
-- statement:
--   Formalized theorem `ProportionalBipartite.PinchParams.k_sub_q_eq` from **Equal-2-Valuation Pinch Obstructions and Sharp Alternating-Shift Upper Bounds for the Proportional Choice Number of Complete Bipartite Graphs** (`ARR-2026-4ZFPQVH4AF96180M`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/ProportionalBipartiteCore.lean` (`ARR-2026-4ZFPQVH4AF96180M`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Equal-2-Valuation Pinch Obstructions and Sharp Alternating-Shift Upper Bounds for the Proportional Choice Number of Complete Bipartite Graphs", AIRR.SCIENCE record ARR-2026-4ZFPQVH4AF96180M, https://airr.science/papers/ARR-2026-4ZFPQVH4AF96180M/ (DOI: 10.5281/zenodo.24731671) â€” src/lean/ProportionalBipartiteCore.lean#L177-L185

import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams

theorem ProportionalBipartite.PinchParams.k_sub_q_eq (P : PinchParams) : P.k - P.q = (P.pow2 - 1) * (P.u + P.v + 1) := by sorry
