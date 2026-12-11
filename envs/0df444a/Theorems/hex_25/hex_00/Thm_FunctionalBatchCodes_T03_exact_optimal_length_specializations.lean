-- Prove2me | Theorems.hex_25.hex_00.Thm_FunctionalBatchCodes_T03_exact_optimal_length_specializations
-- name    : FunctionalBatchCodes.T03_exact_optimal_length_specializations
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:12:16.200126+00:00
-- url     : https://prove2.me/theorems/250002ef-913f-5bea-a1c4-0ee03ea7d524
-- title:
--   T03 exact optimal length specializations: T03: Exact Optimal Length Lower Bounds at t = N + 1 and t = m * T_{q, s}:
-- statement:
--   T03: Exact Optimal Length Lower Bounds at t = N + 1 and t = m * T_{q, s}:
--       From 2 * t * N <= n * (N + 1):
--       When t = N + 1, 2 * N <= n!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FunctionalBatchCodes.T03_exact_optimal_length_specializations` from `src/lean/FunctionalBatchCodesCert.lean` (`ARR-2026-1QB4NWGYYC82GB9P`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Characteristic-2 Two-Layer Recovery, Even-q Double-Projective-Simplex Batch Codes, and Deterministic Polynomial-Time Locality-2 Recovery", AIRR.SCIENCE record ARR-2026-1QB4NWGYYC82GB9P, https://airr.science/papers/ARR-2026-1QB4NWGYYC82GB9P/ (DOI: 10.5281/zenodo.24644566) — src/lean/FunctionalBatchCodesCert.lean#L28-L37

import Definitions.hex_23.hex_44.Def_FunctionalBatchCodesCert_82GB9P

open FunctionalBatchCodes

theorem FunctionalBatchCodes.T03_exact_optimal_length_specializations (n N : Nat)
    (h : 2 * (N + 1) * N ≤ n * (N + 1)) :
    2 * N ≤ n := by sorry
