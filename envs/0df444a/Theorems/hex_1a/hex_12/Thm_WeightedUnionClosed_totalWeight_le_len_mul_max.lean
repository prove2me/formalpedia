-- Prove2me | Theorems.hex_1a.hex_12.Thm_WeightedUnionClosed_totalWeight_le_len_mul_max
-- name    : WeightedUnionClosed.totalWeight_le_len_mul_max
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T13:37:09.219125+00:00
-- url     : https://prove2.me/theorems/1a12dfb7-3b10-5c8d-aa98-3b9ce2e40320
-- title:
--   Total Weight le len mul max (ARR-2026-21G0J109ZB9CASZE)
-- statement:
--   Formalized theorem `WeightedUnionClosed.totalWeight_le_len_mul_max` from **Sharp Thresholds for Weighted Union-Closed Set Systems: The Exact L-Level Scaling Law, Dynamic-Range Barriers, and Power-Mean Phase Transition** (`ARR-2026-21G0J109ZB9CASZE`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/WeightedUnionClosedCore.lean` (`ARR-2026-21G0J109ZB9CASZE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Thresholds for Weighted Union-Closed Set Systems: The Exact L-Level Scaling Law, Dynamic-Range Barriers, and Power-Mean Phase Transition", AIRR.SCIENCE record ARR-2026-21G0J109ZB9CASZE, https://airr.science/papers/ARR-2026-21G0J109ZB9CASZE/ (DOI: 10.5281/zenodo.24653393) — src/lean/WeightedUnionClosedCore.lean#L157-L173

import Definitions.hex_73.hex_32.Def_WeightedUnionClosedCore_9CASZE

open WeightedUnionClosed

theorem WeightedUnionClosed.totalWeight_le_len_mul_max (prev : Nat) (pairs : List (Nat × Nat)) :
    totalWeight prev pairs ≤ pairs.length * maxLevelMass pairs := by sorry
