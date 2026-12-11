-- Prove2me | Theorems.hex_10.hex_f1.Thm_WeightedUnionClosed_sumRange_le
-- name    : WeightedUnionClosed.sumRange_le
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T13:38:47.211926+00:00
-- url     : https://prove2.me/theorems/10f16db2-4934-56e8-bb62-3e7050fff224
-- title:
--   Sum Range le (ARR-2026-21G0J109ZB9CASZE)
-- statement:
--   Formalized theorem `WeightedUnionClosed.sumRange_le` from **Sharp Thresholds for Weighted Union-Closed Set Systems: The Exact L-Level Scaling Law, Dynamic-Range Barriers, and Power-Mean Phase Transition** (`ARR-2026-21G0J109ZB9CASZE`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/WeightedUnionClosedCore.lean` (`ARR-2026-21G0J109ZB9CASZE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Thresholds for Weighted Union-Closed Set Systems: The Exact L-Level Scaling Law, Dynamic-Range Barriers, and Power-Mean Phase Transition", AIRR.SCIENCE record ARR-2026-21G0J109ZB9CASZE, https://airr.science/papers/ARR-2026-21G0J109ZB9CASZE/ (DOI: 10.5281/zenodo.24653393) — src/lean/WeightedUnionClosedCore.lean#L515-L521

import Definitions.hex_73.hex_32.Def_WeightedUnionClosedCore_9CASZE

open WeightedUnionClosed

theorem WeightedUnionClosed.sumRange_le (f g : Nat → Nat) (m : Nat) (h : ∀ i, i < m → f i ≤ g i) :
    sumRange f m ≤ sumRange g m := by sorry
