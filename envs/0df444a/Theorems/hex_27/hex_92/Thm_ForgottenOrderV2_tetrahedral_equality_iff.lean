-- Prove2me | Theorems.hex_27.hex_92.Thm_ForgottenOrderV2_tetrahedral_equality_iff
-- name    : ForgottenOrderV2.tetrahedral_equality_iff
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:29:28.920453+00:00
-- url     : https://prove2.me/theorems/27929d2b-cef5-59c0-9b99-147f7308682b
-- title:
--   Tetrahedral equality iff: Equality in Theorem 5.2 forces isotropy `3 * m1 = 3 * m2 = 3 * m3 = 4 * R`
-- statement:
--   Equality in Theorem 5.2 forces isotropy `3 * m1 = 3 * m2 = 3 * m3 = 4 * R`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ForgottenOrderV2.tetrahedral_equality_iff` from `lean/ForgottenOrderV2.lean` (`ARR-2026-1PT4297HNX9T4RBD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Costs and Exact Semigroups from Forgotten Quantum Order", AIRR.SCIENCE record ARR-2026-1PT4297HNX9T4RBD, https://airr.science/papers/ARR-2026-1PT4297HNX9T4RBD/ — lean/ForgottenOrderV2.lean#L260-L278

import Definitions.hex_fe.hex_76.Def_ForgottenOrderV2_9T4RBD

open ForgottenOrderV2

theorem ForgottenOrderV2.tetrahedral_equality_iff (m1 m2 m3 R : Int)
    (h12 : m2 ≤ m1) (h23 : m3 ≤ m2) (hR : 0 < R) (hsum : m1 + m2 + m3 = 4 * R) :
    (9 * m3 * (m1 + m2) = 32 * R * R) ↔ (3 * m1 = 4 * R ∧ 3 * m2 = 4 * R ∧ 3 * m3 = 4 * R) := by sorry
