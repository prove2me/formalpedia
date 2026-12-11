-- Prove2me | Theorems.hex_04.hex_f1.Thm_WeightedUnionClosed_gated_family_union_closed
-- name    : WeightedUnionClosed.gated_family_union_closed
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T13:37:47.831964+00:00
-- url     : https://prove2.me/theorems/04f1af9c-0e39-5dee-beac-47fae2bf35d1
-- title:
--   Gated family union closed: Theorem 3.2 (Universal Gated Family Union-Closure):
-- statement:
--   Theorem 3.2 (Universal Gated Family Union-Closure):
--       For ANY union-closed gate family `H` on `2^(E')` whose maximum element `Emax` satisfies
--       `∀ T, H T → bUnion Emax T = Emax`, the gated family `GatedFamily H Emax` is union-closed!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WeightedUnionClosed.gated_family_union_closed` from `src/lean/WeightedUnionClosedCore.lean` (`ARR-2026-21G0J109ZB9CASZE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Thresholds for Weighted Union-Closed Set Systems: The Exact L-Level Scaling Law, Dynamic-Range Barriers, and Power-Mean Phase Transition", AIRR.SCIENCE record ARR-2026-21G0J109ZB9CASZE, https://airr.science/papers/ARR-2026-21G0J109ZB9CASZE/ (DOI: 10.5281/zenodo.24653393) — src/lean/WeightedUnionClosedCore.lean#L274-L301

import Definitions.hex_73.hex_32.Def_WeightedUnionClosedCore_9CASZE

open WeightedUnionClosed

theorem WeightedUnionClosed.gated_family_union_closed {U E' : Type} (H : (E' → Bool) → Prop) (Emax : E' → Bool)
    (hH : IsUnionClosed (subsetSemilattice E') H)
    (hmax : ∀ T, H T → bUnion Emax T = Emax) :
    IsUnionClosed (subsetSemilattice (Sum U (U × E'))) (GatedFamily H Emax) := by sorry
