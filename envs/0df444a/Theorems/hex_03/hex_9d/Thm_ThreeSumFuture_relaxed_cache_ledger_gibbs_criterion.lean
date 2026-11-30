-- Prove2me | Theorems.hex_03.hex_9d.Thm_ThreeSumFuture_relaxed_cache_ledger_gibbs_criterion
-- name    : ThreeSumFuture.relaxed_cache_ledger_gibbs_criterion
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T21:55:54.226503+00:00
-- url     : https://prove2.me/theorems/039db0ab-dfe1-50a8-8c05-76907f710b70
-- title:
--   An exact Gibbs criterion for two active cache exponents
-- statement:
--   Let $Q$ have at least two labels, let $a(q)$ be a real cost for each label, and let $b$ be the logarithmic bank cost. Fix a positive slope $w$ and a target exponent $\gamma$ with $c=(1+w)\gamma-2>0$.
--
--   There is a probability law $p$ of positive entropy and a real threshold $\tau$ for which both terms
--   $$2(b+\tau),\qquad 2H(p)+\sum_qp(q)a(q)-2w\tau$$
--   are strictly below $\gamma H(p)$ exactly when
--   $$2wb<c\log\sum_q\exp(-a(q)/c).$$
--   The criterion removes the profile and threshold from the relaxed feasibility check. A complete 3SUM algorithm also has other runtime and feasibility conditions.
-- source:
--   Original variational reformulation of the weighted-cache exponent ledger by Jionghan Wang. Context: PROOF.md §1–2, https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/e1ae71db2231f172c6541820e2ce0a54aa14fc64/PROOF.md

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset
open scoped BigOperators

set_option maxHeartbeats 1200000

theorem ThreeSumFuture.relaxed_cache_ledger_gibbs_criterion {Q : Type} [Fintype Q] [Nontrivial Q]
    (cost : Q → ℝ) (bankLog w exponent : ℝ) (hw : 0 < w)
    (hc : 0 < (1 + w) * exponent - 2) :
    let c := (1 + w) * exponent - 2
    let H := fun p : Q → ℝ => ∑ i, Real.negMulLog (p i)
    let Z := ∑ i, Real.exp (-cost i / c)
    (∃ p : Q → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ 0 < H p ∧
      ∃ τ : ℝ, 2 * (bankLog + τ) < exponent * H p ∧
        2 * H p + (∑ i, p i * cost i) - 2 * w * τ < exponent * H p) ↔
    2 * w * bankLog < c * Real.log Z := by sorry
