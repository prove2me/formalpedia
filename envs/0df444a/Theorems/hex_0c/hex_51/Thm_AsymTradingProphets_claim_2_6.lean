-- Prove2me | Theorems.hex_0c.hex_51.Thm_AsymTradingProphets_claim_2_6
-- name    : AsymTradingProphets.claim_2_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T20:57:27.638579+00:00
-- url     : https://prove2.me/theorems/0c51ffdd-f5a4-5f6e-887b-47624cf2971b
-- title:
--   Claim 2.6 — the output x̃ of Algorithm 1 on an optimal x* is feasible for LPRelax with LP(x̃) = LP(x*)
-- statement:
--   Claim 2.6 (arXiv:2607.01516v1, p. 10). The output $\tilde x$ of Algorithm 1 on an optimal solution $x^*$ of LPRelax is optimal: $\tilde x$ is feasible and $\mathrm{LP}(\tilde x)=\mathrm{LP}(x^*)$.
--
--   Differences from the source:
--   - reading: Bernoulli Assumption (p. 6): request t is (b_t, s_t) w.p. p_t and (+∞, 0) otherwise; request 0 is (0, 0) with p_0 = 1 → BernoulliData: p_t ∈ [0,1] and real prices b_t, s_t on {0} ∪ [T] with p_0 = 1, b_0 = s_0 = 0; toInstance is the instance with B = B0 = 1 whose request t ∈ [T] (Lean index t - 1) has law Ber((b_t, s_t), (+∞, 0), p_t); reason: LPRelax's objective x_{i,j}(s_j - b_i) is real-valued, so the informative tuple has real prices; request 0 is the initial copy
--   - encoding: variables x_{i,j} for 0 ≤ i < j ≤ T → x : Fin (T+1) → Fin (T+1) → ℝ with x_{i,j} = 0 required for j ≤ i (part of LPFeasible); reason: Lean convention; same feasible set
--   - reading: 'the output x̃ of Algorithm 1' (termination is not proved in the paper) → IsAlg1Output x* x̃: x̃ is reached from x* by finitely many iterations of lines 3-5 and no crossing pair 0 ≤ i < i' < j' < j with x̃_{i,j}, x̃_{i',j'} > 0 is left; reason: an output of the while loop is exactly a terminal point of a finite run
--   - generalization: standing convention T ≥ B0 = 1 (p. 3) → T = 0 allowed; reason: the convention is 'only for simplicity' (p. 3); with no request every quantity in the statement is 0, so the source's instances are a special case
-- source:
--   arXiv:2607.01516v1, Claim 2.6, p. 10 (PDF 10)

import Mathlib
import Definitions.hex_64.hex_1c.Def_AsymTradingProphets_Uncrossing
set_option autoImplicit false

open MeasureTheory

namespace AsymTradingProphets

/-- Claim 2.6 (arXiv:2607.01516v1, p. 10). The output `x̃` of Algorithm 1 on an optimal solution
`x*` of `LPRelax` is an optimal solution: `x̃` is feasible and `LP(x̃) = LP(x*)`. -/
theorem claim_2_6 {T : ℕ} (d : BernoulliData T) (xstar xt : LPVar T) (hopt : LPOptimal d xstar)
    (hout : IsAlg1Output xstar xt) :
    LPFeasible d xt ∧ LPObj d xt = LPObj d xstar := by sorry

end AsymTradingProphets
