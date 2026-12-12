-- Prove2me | Theorems.hex_48.hex_11.Thm_StabilizerExtentGeometry_pow_add2_mul
-- name    : StabilizerExtentGeometry.pow_add2_mul
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T00:58:20.751393+00:00
-- url     : https://prove2.me/theorems/4811663a-7ae9-53ac-a620-10a7f5ac2365
-- title:
--   Pow add2 mul (ARR-2026-1QCYDHC8HD83JB5A)
-- statement:
--   Formalized theorem `StabilizerExtentGeometry.pow_add2_mul` from **Exact Stabilizer Extent and Fidelity Geometry: Multi-Phase Weight-1 Diagrams, Affine-Fiber Multiplicativity, Dicke-State Quadratic-Phase Separation, and the Complete Qudit Strange-Norrell Dichotomy** (`ARR-2026-1QCYDHC8HD83JB5A`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/StabilizerExtentGeometry.lean` (`ARR-2026-1QCYDHC8HD83JB5A`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Stabilizer Extent and Fidelity Geometry: Multi-Phase Weight-1 Diagrams, Affine-Fiber Multiplicativity, Dicke-State Quadratic-Phase Separation, and the Com", AIRR.SCIENCE record ARR-2026-1QCYDHC8HD83JB5A, https://airr.science/papers/ARR-2026-1QCYDHC8HD83JB5A/ — src/lean/StabilizerExtentGeometry.lean#L22-L31

import Definitions.hex_12.hex_45.Def_StabilizerExtentGeometry_83JB5A

open StabilizerExtentGeometry

theorem StabilizerExtentGeometry.pow_add2_mul (b n : Nat) (hn : 2 ≤ n) : b ^ n = (b * b) * b ^ (n - 2) := by sorry
