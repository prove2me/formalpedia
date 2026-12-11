-- Prove2me | Theorems.hex_31.hex_d1.Thm_FunctionalBatchCodes_T15_projective_simplex_s2_exact_capacity
-- name    : FunctionalBatchCodes.T15_projective_simplex_s2_exact_capacity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T12:13:42.180625+00:00
-- url     : https://prove2.me/theorems/31d1bcf2-a5bd-5180-88ea-74888947b5de
-- title:
--   T15 projective simplex s2 exact capacity: T15: Constructive Single-Projective-Simplex P_{q, 2} Exact Capacity Proof (Theorem 4):
-- statement:
--   T15: Constructive Single-Projective-Simplex P_{q, 2} Exact Capacity Proof (Theorem 4):
--       In F_q^2 (N = q + 1 lines), for ANY list of t <= (q + 2) / 2 requests hitting d >= 1 distinct lines,
--       using 1 single server on each of the d distinct lines and 2 servers for each of the remaining t - d
--       repeated requests uses d + 2*(t - d) = 2*t - d <= 2*t - 1 <= q + 1 = N servers!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FunctionalBatchCodes.T15_projective_simplex_s2_exact_capacity` from `src/lean/FunctionalBatchCodesCert.lean` (`ARR-2026-1QB4NWGYYC82GB9P`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Characteristic-2 Two-Layer Recovery, Even-q Double-Projective-Simplex Batch Codes, and Deterministic Polynomial-Time Locality-2 Recovery", AIRR.SCIENCE record ARR-2026-1QB4NWGYYC82GB9P, https://airr.science/papers/ARR-2026-1QB4NWGYYC82GB9P/ (DOI: 10.5281/zenodo.24644566) — src/lean/FunctionalBatchCodesCert.lean#L186-L193

import Definitions.hex_23.hex_44.Def_FunctionalBatchCodesCert_82GB9P

open FunctionalBatchCodes

theorem FunctionalBatchCodes.T15_projective_simplex_s2_exact_capacity (q t d : Nat)
    (hd1 : 1 ≤ d) (hdt : d ≤ t) (ht : 2 * t ≤ q + 2) :
    d + 2 * (t - d) ≤ q + 1 := by sorry
