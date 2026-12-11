-- Prove2me | Theorems.hex_37.hex_50.Thm_WeightedUnionClosed_admissible_iff_superlevels_union_closed
-- name    : WeightedUnionClosed.admissible_iff_superlevels_union_closed
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T13:36:35.28824+00:00
-- url     : https://prove2.me/theorems/3750c5dd-e14c-5fcf-81f6-0a8f4b9902fa
-- title:
--   Admissible iff superlevels union closed: Theorem 1.1 (Choquet Superlevel Equivalence):
-- statement:
--   Theorem 1.1 (Choquet Superlevel Equivalence):
--       A weight function `w` is admissible IF AND ONLY IF every positive superlevel set
--       `{a | t ≤ w a}` (`t ≥ 1`) is union-closed!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WeightedUnionClosed.admissible_iff_superlevels_union_closed` from `src/lean/WeightedUnionClosedCore.lean` (`ARR-2026-21G0J109ZB9CASZE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Thresholds for Weighted Union-Closed Set Systems: The Exact L-Level Scaling Law, Dynamic-Range Barriers, and Power-Mean Phase Transition", AIRR.SCIENCE record ARR-2026-21G0J109ZB9CASZE, https://airr.science/papers/ARR-2026-21G0J109ZB9CASZE/ (DOI: 10.5281/zenodo.24653393) — src/lean/WeightedUnionClosedCore.lean#L41-L58

import Definitions.hex_73.hex_32.Def_WeightedUnionClosedCore_9CASZE

open WeightedUnionClosed

theorem WeightedUnionClosed.admissible_iff_superlevels_union_closed {α : Type} (J : JoinSemilattice α) (w : α → Nat) :
    IsAdmissible J w ↔ ∀ t : Nat, 1 ≤ t → IsUnionClosed J (superlevel w t) := by sorry
