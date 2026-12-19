-- Prove2me | Theorems.hex_24.hex_e2.Thm_ChoresWMMS_universal_factor_gap
-- name    : ChoresWMMS.universal_factor_gap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:24:54.536234+00:00
-- url     : https://prove2.me/theorems/24e23084-db5e-562e-891d-a8d11054d509
-- title:
--   Optimal universal WMMS factor for chores lies in $[e,\,4.124234528)$
-- statement:
--   The optimal universal WMMS factor for chores lies in $[e,\,4.124234528)$.
--
--   Let $\gamma^\star$ be the infimum of all $\alpha$ such that every finite chore instance (with $n\ge1$ agents with positive weights and additive nonnegative costs) admits an $\alpha$-WMMS allocation. Then
--   $$
--   e\;\le\;\gamma^\star\;<\;4.124234528 .
--   $$
--
--   This is the summary result of Nguyen, Elbassioni and Rothe. The lower bound $e$ comes from the explicit family $I_{t,K}$ of Section 5. The upper bound comes from the existence of $\alpha^\star$-WMMS allocations (Theorem 4.2) together with the value $\alpha^\star=4.1242345271\ldots$ of Lemma 4.1. Together they narrow the previously best-known gap $[2,12]$ to $[e,\,4.124234528]$.
--
--   **Formalization Note** Instances are `ChoresWMMS.Instance (Fin n) (Fin m)` satisfying `Valid` (positive weights, nonnegative costs); $\gamma^\star$ is written as `sInf` of the set of universal factors.
-- source:
--   Nguyen, Elbassioni, Rothe (arXiv:2610.15520), Section 6 (Conclusion), p. 14: 'We showed that every instance admits an α⋆-WMMS allocation with α⋆ < 4.124234528 ... Together, these results narrow the previously best-known gap of [2, 12] to [e, 4.124234528].' Also Section 2, p. 3: 'the results place the optimal universal existence factor between e and 4.124234528.'

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model
import Mathlib.Analysis.SpecialFunctions.Exp

namespace ChoresWMMS

theorem universal_factor_gap :
    Real.exp 1 ≤ sInf {α : ℝ | ∀ (n m : ℕ) [NeZero n] (I : Instance (Fin n) (Fin m)), I.Valid →
        ∃ A : Fin m → Fin n, IsApproxWMMS I α A} ∧
    sInf {α : ℝ | ∀ (n m : ℕ) [NeZero n] (I : Instance (Fin n) (Fin m)), I.Valid →
        ∃ A : Fin m → Fin n, IsApproxWMMS I α A} < 4.124234528 := by sorry

end ChoresWMMS
