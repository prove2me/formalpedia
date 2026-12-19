-- Prove2me | Theorems.hex_35.hex_1a.Thm_ReputationExit_ic_margin_robust
-- name    : ReputationExit.ic_margin_robust
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T16:31:10.788939+00:00
-- url     : https://prove2.me/theorems/351ae008-d2ea-5050-9ece-31ec861424f6
-- title:
--   Robust incentive margin and failure of indifference (Theorem 1 proof)
-- statement:
--   These are the two closing inequality arguments in the proof of Theorem 1 (Markov commitment): why the long-run player cannot be indifferent between $0$ and $c^*$, and hence cannot mix, at clean histories.
--
--   Fix a short-run reply $a$. Write $f = f(a,c^*)$, $v = v(a,c^*)$, and $g = f(a,0)[v(a,0) + \bar V_0]$ for the value of deviating to $0$. Let $V_*$ be the lower Stackelberg payoff and $V_*(\eta)$ its approximation over the replies in $N_\eta = \bigcup_{\beta\in[1-\eta,1]} N(\beta c^*)$.
--
--   1. **Robust margin.** Suppose strict $c^*$-incentive compatibility holds with margin $\varepsilon > 0$, that is, $f\,[v + V_*] \ge g + \varepsilon$. Suppose also $|V_* - V_*(\eta)| < \varepsilon$ and $0 \le f \le 1 - \xi$ for some $\xi > 0$. Then
--   $$f\,[v + V_*(\eta)] \;\ge\; g + \xi\varepsilon \;>\; g .$$
--   2. **No indifference.** Let $W_0$ be the value of playing $0$ and $W_{c^*}$ the value of playing $c^*$. Suppose
--   $$W_0 \le f(a,0)[v(a,0) + V_0] + \varepsilon_1 \quad\text{and}\quad W_{c^*} \ge f(a,c^*)[v(a,c^*) + V_*(\eta)],$$
--   and the incentive constraint holds with slack larger than $\varepsilon_1$:
--   $$f(a,c^*)[v(a,c^*) + V_*(\eta)] - f(a,0)[v(a,0) + V_0] > \varepsilon_1 .$$
--   Then $W_0 < W_{c^*}$. So the indifference condition $W_0 = W_{c^*}$ that mixing requires fails.
-- source:
--   Reputation in the Shadow of Exit (mission resource), Appendix, proof of Theorem 1, pp. 30-31: "f(a,c*)[v(a,c*)+V*(η)] ≥ f(a,c*)[v(a,c*)+V*] − (1−ξ)ε ≥ f(a,0)[v(a,0)+V̄0] + ξε > f(a,0)[v(a,0)+V̄0] using the fact f ≤ 1−ξ", and the preceding indifference contradiction

import Mathlib.Tactic

set_option autoImplicit false

namespace ReputationExit

theorem ic_margin_robust :
    (∀ {f v V Vη g ε ξ : ℝ}, 0 ≤ f → f ≤ 1 - ξ → 0 < ξ → 0 < ε → |V - Vη| < ε →
      g + ε ≤ f * (v + V) → g + ξ * ε ≤ f * (v + Vη) ∧ g < f * (v + Vη)) ∧
    (∀ {W0 Wc B0 D ε₁ : ℝ}, W0 ≤ B0 + ε₁ → D ≤ Wc → ε₁ < D - B0 → W0 < Wc) := by sorry
