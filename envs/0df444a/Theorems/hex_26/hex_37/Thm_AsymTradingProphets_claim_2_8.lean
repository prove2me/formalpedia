-- Prove2me | Theorems.hex_26.hex_37.Thm_AsymTradingProphets_claim_2_8
-- name    : AsymTradingProphets.claim_2_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T20:52:59.957228+00:00
-- url     : https://prove2.me/theorems/2637337e-29ee-5da3-8894-fa357770b0b9
-- title:
--   Claim 2.8 — every feasible x of LPRelax has |Σ_{i=l}^r q^b_i(x) − Σ_{i=l}^r q^s_i(x)| ≤ 1 for 0 ≤ l ≤ r ≤ T
-- statement:
--   Claim 2.8 (arXiv:2607.01516v1, p. 11). Let $x$ be a feasible solution of LPRelax. For every $0\le\ell\le r\le T$, $\left|\sum_{i=\ell}^r q^b_i(x)-\sum_{i=\ell}^r q^s_i(x)\right|\le1$.
--
--   Differences from the source:
--   - reading: Bernoulli Assumption (p. 6): request t is (b_t, s_t) w.p. p_t and (+∞, 0) otherwise; request 0 is (0, 0) with p_0 = 1 → BernoulliData: p_t ∈ [0,1] and real prices b_t, s_t on {0} ∪ [T] with p_0 = 1, b_0 = s_0 = 0; toInstance is the instance with B = B0 = 1 whose request t ∈ [T] (Lean index t - 1) has law Ber((b_t, s_t), (+∞, 0), p_t); reason: LPRelax's objective x_{i,j}(s_j - b_i) is real-valued, so the informative tuple has real prices; request 0 is the initial copy
--   - encoding: variables x_{i,j} for 0 ≤ i < j ≤ T → x : Fin (T+1) → Fin (T+1) → ℝ with x_{i,j} = 0 required for j ≤ i (part of LPFeasible); reason: Lean convention; same feasible set
--   - generalization: standing convention T ≥ B0 = 1 (p. 3) → T = 0 allowed; reason: the convention is 'only for simplicity' (p. 3); with no request every quantity in the statement is 0, so the source's instances are a special case
-- source:
--   arXiv:2607.01516v1, Claim 2.8, p. 11 (PDF 11)

import Mathlib
import Definitions.hex_29.hex_38.Def_AsymTradingProphets_LPRelax
set_option autoImplicit false

open MeasureTheory

namespace AsymTradingProphets

/-- Claim 2.8 (arXiv:2607.01516v1, p. 11). Let `x` be a feasible solution of `LPRelax`. For every
`0 ≤ l ≤ r ≤ T`, `|Σ_{i=l}^r q^b_i(x) - Σ_{i=l}^r q^s_i(x)| ≤ 1`. -/
theorem claim_2_8 {T : ℕ} (d : BernoulliData T) (x : LPVar T) (hx : LPFeasible d x)
    (l r : ℕ) (hlr : l ≤ r) (hr : r ≤ T) :
    |qbSum x l r - qsSum x l r| ≤ 1 := by sorry

end AsymTradingProphets
