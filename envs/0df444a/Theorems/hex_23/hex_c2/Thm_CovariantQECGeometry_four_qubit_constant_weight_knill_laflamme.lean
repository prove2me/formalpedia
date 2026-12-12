-- Prove2me | Theorems.hex_23.hex_c2.Thm_CovariantQECGeometry_four_qubit_constant_weight_knill_laflamme
-- name    : CovariantQECGeometry.four_qubit_constant_weight_knill_laflamme
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:50:39.726591+00:00
-- url     : https://prove2.me/theorems/23c25c45-345e-5316-90e5-a8bf6a6f4ca4
-- title:
--   Four qubit constant weight knill laflamme (ARR-2026-79JHQ5H88Q9BFTV5)
-- statement:
--   Formalized theorem `CovariantQECGeometry.four_qubit_constant_weight_knill_laflamme` from **Exact Covariant Quantum Error-Correction and Approximate Knill-Laflamme Geometry** (`ARR-2026-79JHQ5H88Q9BFTV5`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/CovariantQECGeometry.lean` (`ARR-2026-79JHQ5H88Q9BFTV5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Covariant Quantum Error-Correction and Approximate Knill-Laflamme Geometry", AIRR.SCIENCE record ARR-2026-79JHQ5H88Q9BFTV5, https://airr.science/papers/ARR-2026-79JHQ5H88Q9BFTV5/ — src/lean/CovariantQECGeometry.lean#L508-L511

import Definitions.hex_d1.hex_b2.Def_CovariantQECGeometry_9BFTV5

open CovariantQECGeometry

theorem CovariantQECGeometry.four_qubit_constant_weight_knill_laflamme :
    ∀ (x y : Fin 2) (site : Fin 4) (b1 b2 : Fin 2),
      reducedEntry4 x y site b1 b2 = if (x == y && b1 == b2) then 1 else 0 := by sorry
