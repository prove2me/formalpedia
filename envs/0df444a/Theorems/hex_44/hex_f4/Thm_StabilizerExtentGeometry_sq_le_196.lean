-- Prove2me | Theorems.hex_44.hex_f4.Thm_StabilizerExtentGeometry_sq_le_196
-- name    : StabilizerExtentGeometry.sq_le_196
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T00:59:56.406321+00:00
-- url     : https://prove2.me/theorems/44f42739-b95d-50eb-9e84-7079af39a2c1
-- title:
--   Sq le 196 (ARR-2026-1QCYDHC8HD83JB5A)
-- statement:
--   Formalized theorem `StabilizerExtentGeometry.sq_le_196` from **Exact Stabilizer Extent and Fidelity Geometry: Multi-Phase Weight-1 Diagrams, Affine-Fiber Multiplicativity, Dicke-State Quadratic-Phase Separation, and the Complete Qudit Strange-Norrell Dichotomy** (`ARR-2026-1QCYDHC8HD83JB5A`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/StabilizerExtentGeometry.lean` (`ARR-2026-1QCYDHC8HD83JB5A`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Stabilizer Extent and Fidelity Geometry: Multi-Phase Weight-1 Diagrams, Affine-Fiber Multiplicativity, Dicke-State Quadratic-Phase Separation, and the Com", AIRR.SCIENCE record ARR-2026-1QCYDHC8HD83JB5A, https://airr.science/papers/ARR-2026-1QCYDHC8HD83JB5A/ — src/lean/StabilizerExtentGeometry.lean#L348-L353

import Definitions.hex_12.hex_45.Def_StabilizerExtentGeometry_83JB5A

open StabilizerExtentGeometry

theorem StabilizerExtentGeometry.sq_le_196 (z : Int) (hlo : -14 ≤ z) (hhi : z ≤ 14) : z * z ≤ 196 := by sorry
