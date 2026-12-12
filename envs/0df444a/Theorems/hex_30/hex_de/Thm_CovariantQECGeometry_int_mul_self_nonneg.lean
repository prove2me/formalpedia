-- Prove2me | Theorems.hex_30.hex_de.Thm_CovariantQECGeometry_int_mul_self_nonneg
-- name    : CovariantQECGeometry.int_mul_self_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:47:46.950677+00:00
-- url     : https://prove2.me/theorems/30de87c2-61ed-58a9-9458-a736c0b45225
-- title:
--   Int mul self nonneg (ARR-2026-79JHQ5H88Q9BFTV5)
-- statement:
--   Formalized theorem `CovariantQECGeometry.int_mul_self_nonneg` from **Exact Covariant Quantum Error-Correction and Approximate Knill-Laflamme Geometry** (`ARR-2026-79JHQ5H88Q9BFTV5`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/CovariantQECGeometry.lean` (`ARR-2026-79JHQ5H88Q9BFTV5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Covariant Quantum Error-Correction and Approximate Knill-Laflamme Geometry", AIRR.SCIENCE record ARR-2026-79JHQ5H88Q9BFTV5, https://airr.science/papers/ARR-2026-79JHQ5H88Q9BFTV5/ — src/lean/CovariantQECGeometry.lean#L48-L53

import Definitions.hex_d1.hex_b2.Def_CovariantQECGeometry_9BFTV5

open CovariantQECGeometry

theorem CovariantQECGeometry.int_mul_self_nonneg (x : Int) : 0 ≤ x * x := by sorry
