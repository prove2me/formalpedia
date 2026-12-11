-- Prove2me | Theorems.hex_3c.hex_be.Thm_NonTracialPetzIsingCollapse_thm27_star_cut_upper_bound_leaves_only
-- name    : NonTracialPetzIsingCollapse.thm27_star_cut_upper_bound_leaves_only
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T09:54:25.491675+00:00
-- url     : https://prove2.me/theorems/3cbefc78-0e32-55cb-b0bf-b625f852ca60
-- title:
--   Thm27 star cut upper bound leaves only: Theorem 27: Exact Star-Graph Cut-Block Upper Bound (Leaf-Only Cuts):
-- statement:
--   Theorem 27: Exact Star-Graph Cut-Block Upper Bound (Leaf-Only Cuts):
--       For S_k = K_{1, k}, any cut A of p leaves without the center (1 <= p <= k) gives
--       squared eigenvalue p / (p + 1) <= k^2 / (k + 1) (cleared: p*(k + 1) <= k^2*(p + 1)).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonTracialPetzIsingCollapse.thm27_star_cut_upper_bound_leaves_only` from `lean/NonTracialPetzIsingCollapse.lean` (`ARR-2026-2NC07PWERW9S0RHX`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Tracial Petz Metric Splitting, Unique Harmonic-Metric Survival, Simultaneous-Healing No-Go, and Exact SU(2) Spin-Coherent Entanglement Collapse on n-Qubit D", AIRR.SCIENCE record ARR-2026-2NC07PWERW9S0RHX, https://airr.science/papers/ARR-2026-2NC07PWERW9S0RHX/ — lean/NonTracialPetzIsingCollapse.lean#L300-L309

import Definitions.hex_19.hex_4f.Def_NonTracialPetzIsingCollapse_9S0RHX

open NonTracialPetzIsingCollapse

theorem NonTracialPetzIsingCollapse.thm27_star_cut_upper_bound_leaves_only (k p : Int) (hk : k ≥ 1) (hp1 : p ≥ 1) (hpk : p ≤ k) :
    p * (k + 1) ≤ k * k * (p + 1) := by sorry
