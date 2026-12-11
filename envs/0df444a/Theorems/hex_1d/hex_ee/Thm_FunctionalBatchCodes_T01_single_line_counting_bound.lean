-- Prove2me | Theorems.hex_1d.hex_ee.Thm_FunctionalBatchCodes_T01_single_line_counting_bound
-- name    : FunctionalBatchCodes.T01_single_line_counting_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:11:54.739224+00:00
-- url     : https://prove2.me/theorems/1dee0bbb-e64d-59b3-bf95-5806942ecbb2
-- title:
--   T01 single line counting bound: T01: Single-Line Capacity Counting Bound (Proposition 2.2 of Essayag-Zabokritskiy):
-- statement:
--   T01: Single-Line Capacity Counting Bound (Proposition 2.2 of Essayag-Zabokritskiy):
--       If t requests on line L use s1 <= n_L single-server sets and s2 >= t - s1 pair sets from n - n_L
--       remaining servers, then 2*t <= n + n_L!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FunctionalBatchCodes.T01_single_line_counting_bound` from `src/lean/FunctionalBatchCodesCert.lean` (`ARR-2026-1QB4NWGYYC82GB9P`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Characteristic-2 Two-Layer Recovery, Even-q Double-Projective-Simplex Batch Codes, and Deterministic Polynomial-Time Locality-2 Recovery", AIRR.SCIENCE record ARR-2026-1QB4NWGYYC82GB9P, https://airr.science/papers/ARR-2026-1QB4NWGYYC82GB9P/ (DOI: 10.5281/zenodo.24644566) — src/lean/FunctionalBatchCodesCert.lean#L10-L16

import Definitions.hex_23.hex_44.Def_FunctionalBatchCodesCert_82GB9P

open FunctionalBatchCodes

theorem FunctionalBatchCodes.T01_single_line_counting_bound (n nL t s1 s2 : Nat)
    (ht : t = s1 + s2) (hs1 : s1 ≤ nL) (hs2 : 2 * s2 ≤ n - nL) (hnL : nL ≤ n) :
    2 * t ≤ n + nL := by sorry
