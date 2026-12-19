-- Prove2me | Theorems.hex_2e.hex_45.Thm_ReputationExit_lower_commitment_value_limit
-- name    : ReputationExit.lower_commitment_value_limit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:06:34.501134+00:00
-- url     : https://prove2.me/theorems/2e453be4-3ae3-5096-be31-f33870aebc80
-- title:
--   The lower commitment value $w_\varsigma(c)$ converges to $W(c)=\frac{S(c)(1-\kappa(c))}{1-S(c)}$ as $\varsigma\to0$
-- statement:
--   This is the continuity statement behind the limiting commitment set $c^*(0)$ in Section 5.2 of Luo, *Reputation in the Shadow of Exit* (pp. 21–22). As signals become precise, the regime's value from committing to $c$ converges to an explicit function of the prior.
--
--   **Setting.** Let $G$ be a regime game with action bound $\bar c>0$, prior density $p$ for the regime strength $\theta$, and cost $\kappa$. Assume Assumption 3 (Informational Regularity, p. 20) holds at every noise level $\varsigma\in(0,\varsigma_1)$. In the $\varsigma$-game with action set $[0,\bar c]$, the regime's lower commitment value of $c$ (with $\delta=1$) is
--
--   $$
--   w_\varsigma(c)=\inf_{\pi\in N_\varsigma(c)}\frac{f(\pi)\,(1-\kappa(c))}{1-f(\pi)} .
--   $$
--
--   Here $N_\varsigma(c)$ is the set of dissident Nash equilibria when the regime commits to $c$, and $f(\pi)$ is the regime's survival probability under $\pi$.
--
--   **Statement.** For every $c\in(0,\bar c]$,
--
--   $$
--   \lim_{\varsigma\to0^+}w_\varsigma(c)=W(c):=\frac{S(c)\,(1-\kappa(c))}{1-S(c)},\qquad S(c)=\int_{1/(1+c)}^{\infty}p(\theta)\,d\theta .
--   $$
--
--   In the limit, the regime survives exactly when its strength exceeds the risk-dominant threshold $\frac1{1+c}$. The limit commitment value $W$ is therefore what $c^*(0)$ maximizes. No condition on $\kappa$ is needed.
--
--   **Formalization Note** The left side is `(G.fullEnv ς).lowerResp 1 c`, the platform's lower response value at discount $\delta=1$.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 5.2, pp. 21-22 (definition of c*(0), continuity in parameters; risk-dominant threshold 1/(1+c) by Frankel et al. 2003); Assumption 3, p. 20

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

/-- Luo, arXiv:2404.18884v8, Section 5.2, pp. 21--22 (the "continuity of the problem in parameters" behind c*(0)), under Assumption 3 (p. 20) at all small noise levels: for each `c ∈ (0, c̄]`, the regime's lower commitment value in the ς-game, `inf_{π ∈ N(c)} f(π)(1-κ(c))/(1-f(π))`, converges as ς → 0 to `W(c) = S(c)(1-κ(c))/(1-S(c))`, where `S(c) = P(θ ≥ 1/(1+c))`. -/
theorem lower_commitment_value_limit (G : RegimeGame) (ς1 : ℝ) (hς1 : 0 < ς1)
    (hA3 : ∀ ς ∈ Set.Ioo 0 ς1, G.Assumption3 ς)
    (c : ℝ) (hc0 : 0 < c) (hcm : c ≤ G.cmax) :
    Tendsto (fun ς => (G.fullEnv ς).lowerResp 1 ⟨c, ⟨hc0.le, hcm⟩⟩) (𝓝[>] 0)
      (𝓝 ((∫ θ in Set.Ici (1 / (1 + c)), G.p θ) * (1 - G.kappa c) /
        (1 - ∫ θ in Set.Ici (1 / (1 + c)), G.p θ))) := by sorry

end ReputationExit
