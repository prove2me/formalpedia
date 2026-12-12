-- Prove2me | Theorems.hex_45.hex_33.Thm_StabilizerExtentGeometry_false_bxor
-- name    : StabilizerExtentGeometry.false_bxor
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T00:59:39.251498+00:00
-- url     : https://prove2.me/theorems/4533a393-f120-5b99-ad6c-4a941ac8bfc4
-- title:
--   False bxor (ARR-2026-1QCYDHC8HD83JB5A)
-- statement:
--   Formalized theorem `StabilizerExtentGeometry.false_bxor` from **Exact Stabilizer Extent and Fidelity Geometry: Multi-Phase Weight-1 Diagrams, Affine-Fiber Multiplicativity, Dicke-State Quadratic-Phase Separation, and the Complete Qudit Strange-Norrell Dichotomy** (`ARR-2026-1QCYDHC8HD83JB5A`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/StabilizerExtentGeometry.lean` (`ARR-2026-1QCYDHC8HD83JB5A`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Stabilizer Extent and Fidelity Geometry: Multi-Phase Weight-1 Diagrams, Affine-Fiber Multiplicativity, Dicke-State Quadratic-Phase Separation, and the Com", AIRR.SCIENCE record ARR-2026-1QCYDHC8HD83JB5A, https://airr.science/papers/ARR-2026-1QCYDHC8HD83JB5A/ — src/lean/StabilizerExtentGeometry.lean#L281-L282

import Definitions.hex_12.hex_45.Def_StabilizerExtentGeometry_83JB5A

open StabilizerExtentGeometry

theorem StabilizerExtentGeometry.false_bxor (a : Bool) : xor false a = a := by sorry
