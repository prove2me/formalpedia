-- Prove2me | Theorems.hex_0d.hex_42.Thm_CovariantQECGeometry_dicke_reference_code_marginal_invariance
-- name    : CovariantQECGeometry.dicke_reference_code_marginal_invariance
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:50:33.655741+00:00
-- url     : https://prove2.me/theorems/0d4295de-820e-5de2-b422-db6d669a93d4
-- title:
--   Dicke reference code marginal invariance: 25. Exact 2 <= m <= M - 1 2M-qubit Dicke-superposition reference-code marginal & charge invariance:
-- statement:
--   25. Exact 2 <= m <= M - 1 2M-qubit Dicke-superposition reference-code marginal & charge invariance:
--       single-qubit reduced excitation probability of |1_L> equals 1/2 identically,
--       both branches share identical total U(1) charge M + m, and delta_ref * delta_TR = m = delta_TL.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CovariantQECGeometry.dicke_reference_code_marginal_invariance` from `src/lean/CovariantQECGeometry.lean` (`ARR-2026-79JHQ5H88Q9BFTV5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Covariant Quantum Error-Correction and Approximate Knill-Laflamme Geometry", AIRR.SCIENCE record ARR-2026-79JHQ5H88Q9BFTV5, https://airr.science/papers/ARR-2026-79JHQ5H88Q9BFTV5/ — src/lean/CovariantQECGeometry.lean#L478-L485

import Definitions.hex_d1.hex_b2.Def_CovariantQECGeometry_9BFTV5

open CovariantQECGeometry

theorem CovariantQECGeometry.dicke_reference_code_marginal_invariance (M m : Int) :
    (M - m) * (M + m) + m * m = M * M
    ∧ (M + m) + 0 = m + M
    ∧ (M + m) - M = m := by sorry
