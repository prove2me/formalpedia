-- Prove2me | Theorems.hex_28.hex_3c.Thm_StabilizerExtentGeometry_mul_sq_expand
-- name    : StabilizerExtentGeometry.mul_sq_expand
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T00:58:32.780077+00:00
-- url     : https://prove2.me/theorems/283c858c-15dc-5988-a97f-53c387d0cc13
-- title:
--   Mul sq expand (ARR-2026-1QCYDHC8HD83JB5A)
-- statement:
--   Formalized theorem `StabilizerExtentGeometry.mul_sq_expand` from **Exact Stabilizer Extent and Fidelity Geometry: Multi-Phase Weight-1 Diagrams, Affine-Fiber Multiplicativity, Dicke-State Quadratic-Phase Separation, and the Complete Qudit Strange-Norrell Dichotomy** (`ARR-2026-1QCYDHC8HD83JB5A`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/StabilizerExtentGeometry.lean` (`ARR-2026-1QCYDHC8HD83JB5A`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Stabilizer Extent and Fidelity Geometry: Multi-Phase Weight-1 Diagrams, Affine-Fiber Multiplicativity, Dicke-State Quadratic-Phase Separation, and the Com", AIRR.SCIENCE record ARR-2026-1QCYDHC8HD83JB5A, https://airr.science/papers/ARR-2026-1QCYDHC8HD83JB5A/ — src/lean/StabilizerExtentGeometry.lean#L33-L38

import Definitions.hex_12.hex_45.Def_StabilizerExtentGeometry_83JB5A

open StabilizerExtentGeometry

theorem StabilizerExtentGeometry.mul_sq_expand (a c : Nat) : (a + c) * (a + c) = a * a + 2 * c * a + c * c := by sorry
