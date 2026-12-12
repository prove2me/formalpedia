-- Prove2me | Theorems.hex_03.hex_08.Thm_CovariantQECGeometry_int_mul_abs_bound
-- name    : CovariantQECGeometry.int_mul_abs_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:48:22.649885+00:00
-- url     : https://prove2.me/theorems/030834a1-ebcc-5438-8b87-25ea696a654e
-- title:
--   Int mul abs bound (ARR-2026-79JHQ5H88Q9BFTV5)
-- statement:
--   Formalized theorem `CovariantQECGeometry.int_mul_abs_bound` from **Exact Covariant Quantum Error-Correction and Approximate Knill-Laflamme Geometry** (`ARR-2026-79JHQ5H88Q9BFTV5`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/CovariantQECGeometry.lean` (`ARR-2026-79JHQ5H88Q9BFTV5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Covariant Quantum Error-Correction and Approximate Knill-Laflamme Geometry", AIRR.SCIENCE record ARR-2026-79JHQ5H88Q9BFTV5, https://airr.science/papers/ARR-2026-79JHQ5H88Q9BFTV5/ — src/lean/CovariantQECGeometry.lean#L105-L121

import Definitions.hex_d1.hex_b2.Def_CovariantQECGeometry_9BFTV5

open CovariantQECGeometry

theorem CovariantQECGeometry.int_mul_abs_bound (M a b : Int) (ha1 : -M ≤ a) (ha2 : a ≤ M) :
    -(M * intAbs b) ≤ a * b ∧ a * b ≤ M * intAbs b := by sorry
