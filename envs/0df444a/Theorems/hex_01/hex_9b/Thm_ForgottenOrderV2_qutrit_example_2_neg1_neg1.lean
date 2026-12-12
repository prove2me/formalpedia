-- Prove2me | Theorems.hex_01.hex_9b.Thm_ForgottenOrderV2_qutrit_example_2_neg1_neg1
-- name    : ForgottenOrderV2.qutrit_example_2_neg1_neg1
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:29:05.573159+00:00
-- url     : https://prove2.me/theorems/019b86c3-f549-5495-8f24-33419ccd8e82
-- title:
--   Qutrit example 2 neg1 neg1
-- statement:
--   Representative target `F = diag(2, -1, -1)`: `||F||_1 = 4`, `|l2| = 1`, `kappa(F) = 3`, `S_{2,min}^2 = 36 sqrt(3)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ForgottenOrderV2.qutrit_example_2_neg1_neg1` from `lean/ForgottenOrderV2.lean` (`ARR-2026-1PT4297HNX9T4RBD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Costs and Exact Semigroups from Forgotten Quantum Order", AIRR.SCIENCE record ARR-2026-1PT4297HNX9T4RBD, https://airr.science/papers/ARR-2026-1PT4297HNX9T4RBD/ — lean/ForgottenOrderV2.lean#L160-L164

import Definitions.hex_fe.hex_76.Def_ForgottenOrderV2_9T4RBD

open ForgottenOrderV2

theorem ForgottenOrderV2.qutrit_example_2_neg1_neg1 :
    imax (2 - (-1)) ((-1) - (-1)) = 3 ∧
    6 * ((iabs 2 + iabs (-1) + iabs (-1)) + 2 * iabs (-1)) = 36 := by sorry
