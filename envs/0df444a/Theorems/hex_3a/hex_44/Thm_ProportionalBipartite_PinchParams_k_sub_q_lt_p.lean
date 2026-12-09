-- Prove2me | Theorems.hex_3a.hex_44.Thm_ProportionalBipartite_PinchParams_k_sub_q_lt_p
-- name    : ProportionalBipartite.PinchParams.k_sub_q_lt_p
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T14:41:04.122253+00:00
-- url     : https://prove2.me/theorems/3a44b5b2-8cc9-5fd3-ae6a-9e89506749be
-- title:
--   K sub q lt p: Cyclic list-validity inequality `k - q < p` (each vertex of B receives `k - q` distinct colors from `P_B`)
-- statement:
--   Cyclic list-validity inequality `k - q < p` (each vertex of B receives `k - q` distinct colors from `P_B`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ProportionalBipartite.PinchParams.k_sub_q_lt_p` from `src/lean/ProportionalBipartiteCore.lean` (`ARR-2026-4ZFPQVH4AF96180M`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Equal-2-Valuation Pinch Obstructions and Sharp Alternating-Shift Upper Bounds for the Proportional Choice Number of Complete Bipartite Graphs", AIRR.SCIENCE record ARR-2026-4ZFPQVH4AF96180M, https://airr.science/papers/ARR-2026-4ZFPQVH4AF96180M/ (DOI: 10.5281/zenodo.24731671) â€” src/lean/ProportionalBipartiteCore.lean#L198-L204

import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams

theorem ProportionalBipartite.PinchParams.k_sub_q_lt_p (P : PinchParams) : P.k - P.q < P.p := by sorry
