-- Prove2me | Theorems.hex_04.hex_c1.Thm_StabilizerExtentGeometry_strange_strict_submultiplicativity_all_n
-- name    : StabilizerExtentGeometry.strange_strict_submultiplicativity_all_n
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T01:00:32.587035+00:00
-- url     : https://prove2.me/theorems/04c1f993-8301-5d80-947c-620e838e0f7f
-- title:
--   Strange strict submultiplicativity all n: Strict all-n submultiplicativity of Strange-state extent: 3^(n/2) * 2^(n % 2) < 2^n for all n >= 2
-- statement:
--   Strict all-n submultiplicativity of Strange-state extent: 3^(n/2) * 2^(n % 2) < 2^n for all n >= 2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `StabilizerExtentGeometry.strange_strict_submultiplicativity_all_n` from `src/lean/StabilizerExtentGeometry.lean` (`ARR-2026-1QCYDHC8HD83JB5A`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Stabilizer Extent and Fidelity Geometry: Multi-Phase Weight-1 Diagrams, Affine-Fiber Multiplicativity, Dicke-State Quadratic-Phase Separation, and the Com", AIRR.SCIENCE record ARR-2026-1QCYDHC8HD83JB5A, https://airr.science/papers/ARR-2026-1QCYDHC8HD83JB5A/ — src/lean/StabilizerExtentGeometry.lean#L607-L626

import Definitions.hex_12.hex_45.Def_StabilizerExtentGeometry_83JB5A

open StabilizerExtentGeometry

theorem StabilizerExtentGeometry.strange_strict_submultiplicativity_all_n :
    ∀ n : Nat, 2 ≤ n → 3 ^ (n / 2) * 2 ^ (n % 2) < 2 ^ n := by sorry
