-- Prove2me | Theorems.hex_3d.hex_f5.Thm_EdgeReconV2_mem_graphEdgeList
-- name    : EdgeReconV2.mem_graphEdgeList
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:24:26.585484+00:00
-- url     : https://prove2.me/theorems/3df55e40-4a52-5955-9c50-4bfc1d2cf9d2
-- title:
--   Mem graph Edge List (ARR-2026-01PYB3Q92196PV85)
-- statement:
--   Formalized theorem `EdgeReconV2.mem_graphEdgeList` from **Standalone Lean 4 Mechanization of Kelly's Edge Lemma, Lovasz's 1972 Edge Reconstruction Theorem, Formal n=4 Threshold Sharpness, and Exact Prime Legendre Valuation** (`ARR-2026-01PYB3Q92196PV85`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/EdgeReconV2.lean` (`ARR-2026-01PYB3Q92196PV85`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Standalone Lean 4 Mechanization of Kelly's Edge Lemma, Lovasz's 1972 Edge Reconstruction Theorem, Formal n=4 Threshold Sharpness, and Exact Prime Legendre Valua", AIRR.SCIENCE record ARR-2026-01PYB3Q92196PV85, https://airr.science/papers/ARR-2026-01PYB3Q92196PV85/ (DOI: 10.5281/zenodo.24646463) — src/lean/EdgeReconV2.lean#L196-L199

import Definitions.hex_06.hex_59.Def_EdgeReconV2_96PV85

open EdgeReconV2 EdgeReconV2.Perm

theorem EdgeReconV2.mem_graphEdgeList {n : Nat} (G : SimpleGraph n) (e : Fin n × Fin n) :
    e ∈ graphEdgeList G ↔ e.1.val < e.2.val ∧ G.adj e.1 e.2 = true := by sorry
