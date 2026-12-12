-- Prove2me | Theorems.hex_05.hex_1e.Thm_PlancherelHookResolventSharp_lambda_odd_double_fact_identity
-- name    : PlancherelHookResolventSharp.lambda_odd_double_fact_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T17:09:02.989742+00:00
-- url     : https://prove2.me/theorems/051ebe12-8c66-5b6d-8dea-bff310c4d0f6
-- title:
--   Lambda odd double fact identity: Theorem 5: Universal odd-double-factorial identity for Lambda_{m-1}
-- statement:
--   Theorem 5: Universal odd-double-factorial identity for Lambda_{m-1}.
--       For all k = m - 1 >= 0,
--         (2k)! * (2k + 1)! * (k + 1) = 4^k * k! * (k + 1)! * (2k - 1)!! * (2k + 1)!!
--       (which drives the exact all-r Catalan cancellation in Theorem 3.1(a)).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PlancherelHookResolventSharp.lambda_odd_double_fact_identity` from `lean/PlancherelHookResolventSharp.lean` (`ARR-2026-1XQA10SDPE8QXT96`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Plancherel Hook-Length Resolvent, All-r Catalan-Free Half-Integer Extinction Law with Odd-Harmonic Constants, Inverse-Square Bridge, and Order-3 Alter", AIRR.SCIENCE record ARR-2026-1XQA10SDPE8QXT96, https://airr.science/papers/ARR-2026-1XQA10SDPE8QXT96/ — lean/PlancherelHookResolventSharp.lean#L192-L205

import Definitions.hex_ae.hex_10.Def_PlancherelHookResolventSharp_8QXT96

open PlancherelHookResolventSharp

theorem PlancherelHookResolventSharp.lambda_odd_double_fact_identity (k : Nat) :
    (fact (2 * k) * fact (2 * k + 1)) * (k + 1) =
    (4 ^ k) * fact k * fact (k + 1) * oddDoubleFact k * oddDoubleFact (k + 1) := by sorry
