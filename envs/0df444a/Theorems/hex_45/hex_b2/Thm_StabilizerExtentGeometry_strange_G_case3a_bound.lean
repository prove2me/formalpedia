-- Prove2me | Theorems.hex_45.hex_b2.Thm_StabilizerExtentGeometry_strange_G_case3a_bound
-- name    : StabilizerExtentGeometry.strange_G_case3a_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T01:01:39.622903+00:00
-- url     : https://prove2.me/theorems/45b2b760-2839-5c9d-bdd6-e5ec8f70b1a6
-- title:
--   Strange G case3a bound: Inductive Scaling Law 4 (Case 3a of Theorem 5.1):
-- statement:
--   Inductive Scaling Law 4 (Case 3a of Theorem 5.1):
--       (1/2) g(n-1, k-1) <= g(n, k), cleared by 6^n as 3 * G(n-1, k-1) <= G(n, k),
--       for ALL n >= 1 and ALL 1 <= k <= 2*n - 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `StabilizerExtentGeometry.strange_G_case3a_bound` from `src/lean/StabilizerExtentGeometry.lean` (`ARR-2026-1QCYDHC8HD83JB5A`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Stabilizer Extent and Fidelity Geometry: Multi-Phase Weight-1 Diagrams, Affine-Fiber Multiplicativity, Dicke-State Quadratic-Phase Separation, and the Com", AIRR.SCIENCE record ARR-2026-1QCYDHC8HD83JB5A, https://airr.science/papers/ARR-2026-1QCYDHC8HD83JB5A/ — src/lean/StabilizerExtentGeometry.lean#L484-L511

import Definitions.hex_12.hex_45.Def_StabilizerExtentGeometry_83JB5A

open StabilizerExtentGeometry

theorem StabilizerExtentGeometry.strange_G_case3a_bound (n k : Nat) (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * n - 1) :
    3 * G_strange (n - 1) (k - 1) ≤ G_strange n k := by sorry
