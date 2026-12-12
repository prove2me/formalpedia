-- Prove2me | Theorems.hex_20.hex_1a.Thm_CovariantQECGeometry_barnum_knill_depolarizing_exact_saturation
-- name    : CovariantQECGeometry.barnum_knill_depolarizing_exact_saturation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:49:26.125084+00:00
-- url     : https://prove2.me/theorems/201af5b3-6720-56f0-b8e2-5f09ed48ae57
-- title:
--   Barnum knill depolarizing exact saturation: 11. Exact saturation of Theorem 3.1 for all K >= 2 and all s = a/b in [0, 1]
-- statement:
--   11. Exact saturation of Theorem 3.1 for all K >= 2 and all s = a/b in [0, 1]
--       by the K-dimensional depolarizing channel.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CovariantQECGeometry.barnum_knill_depolarizing_exact_saturation` from `src/lean/CovariantQECGeometry.lean` (`ARR-2026-79JHQ5H88Q9BFTV5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Covariant Quantum Error-Correction and Approximate Knill-Laflamme Geometry", AIRR.SCIENCE record ARR-2026-79JHQ5H88Q9BFTV5, https://airr.science/papers/ARR-2026-79JHQ5H88Q9BFTV5/ — src/lean/CovariantQECGeometry.lean#L290-L295

import Definitions.hex_d1.hex_b2.Def_CovariantQECGeometry_9BFTV5

open CovariantQECGeometry

theorem CovariantQECGeometry.barnum_knill_depolarizing_exact_saturation (K a b : Int) :
    (a * (K ^ 2 - 1) + b) ^ 2 * (K ^ 2 - 1) + (b * K ^ 2 - (a * (K ^ 2 - 1) + b)) ^ 2
    = (a ^ 2 * (K ^ 2 - 1) + b ^ 2) * K ^ 2 * (K ^ 2 - 1) := by sorry
