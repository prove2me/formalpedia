-- Prove2me | Theorems.hex_37.hex_01.Thm_WeightedUnionClosed_global_monotone_half_bound
-- name    : WeightedUnionClosed.global_monotone_half_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T13:39:05.404233+00:00
-- url     : https://prove2.me/theorems/37016bd3-676d-5665-ae3e-bb90b2c6897b
-- title:
--   Global monotone half bound: Theorem 4.2 (Regime III Universal `≥ 1/2` Pairing Theorem):
-- statement:
--   Theorem 4.2 (Regime III Universal `≥ 1/2` Pairing Theorem):
--       For ANY finite boolean cube of `N` pairs `(A_i, A_i ∪ {x})` (`i = 0 .. N-1`)
--       and ANY weight function satisfying `w(A_i) ≤ w(A_i ∪ {x})` for all `i < N`,
--       `2 * ∑ w(A_i ∪ {x}) ≥ ∑ (w(A_i) + w(A_i ∪ {x}))`, i.e., `p_x(w) ≥ 1 / 2` for EVERY coordinate `x`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WeightedUnionClosed.global_monotone_half_bound` from `src/lean/WeightedUnionClosedCore.lean` (`ARR-2026-21G0J109ZB9CASZE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Thresholds for Weighted Union-Closed Set Systems: The Exact L-Level Scaling Law, Dynamic-Range Barriers, and Power-Mean Phase Transition", AIRR.SCIENCE record ARR-2026-21G0J109ZB9CASZE, https://airr.science/papers/ARR-2026-21G0J109ZB9CASZE/ (DOI: 10.5281/zenodo.24653393) — src/lean/WeightedUnionClosedCore.lean#L523-L532

import Definitions.hex_73.hex_32.Def_WeightedUnionClosedCore_9CASZE

open WeightedUnionClosed

theorem WeightedUnionClosed.global_monotone_half_bound (N : Nat) (wWithout wWith : Nat → Nat)
    (hmon : ∀ i, i < N → wWithout i ≤ wWith i) :
    sumRange (fun i => wWithout i + wWith i) N ≤ 2 * sumRange wWith N := by sorry
