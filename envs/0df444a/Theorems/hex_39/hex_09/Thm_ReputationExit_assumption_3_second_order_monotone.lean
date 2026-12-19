-- Prove2me | Theorems.hex_39.hex_09.Thm_ReputationExit_assumption_3_second_order_monotone
-- name    : ReputationExit.assumption_3_second_order_monotone
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:52:01.683876+00:00
-- url     : https://prove2.me/theorems/3909b2f7-e874-5f2a-9ef0-dace056ddb19
-- title:
--   Assumption 3: second-order monotonicity follows from first-order monotonicity
-- statement:
--   Assumption 3 of Luo, *Reputation in the Shadow of Exit* (p. 20), asks for two separate monotonicity properties:
--
--   - in part (2), the first-order belief $F_\theta(\cdot\mid x)$ about the fundamental is decreasing in the signal $x$;
--   - in part (3), the second-order belief $F_x(\cdot\mid x)$ about another dissident's signal is decreasing in $x$.
--
--   This theorem shows that the second property is a consequence of the first.
--
--   **Setting.** Let $q$ be the noise density and $p$ the prior density. Assume both are continuous, nonnegative and integrable, and that $q$ is bounded. Fix a noise level $\varsigma>0$. Signals are $x=\theta+\varsigma e$, the posterior density of $\theta$ given $x$ is $\pi(\theta\mid x)\propto p(\theta)\,q\big((x-\theta)/\varsigma\big)$, and $F_\theta(\theta\mid x)=\int_{-\infty}^{\theta}\pi(t\mid x)\,dt$. A second dissident's signal $x'=\theta+\varsigma e'$ has conditional distribution
--   $$F_x(a\mid x)=\int_{-\infty}^{a}\int_{\mathbb R}\frac1\varsigma q\Big(\frac{t-\theta}{\varsigma}\Big)\pi(\theta\mid x)\,d\theta\,dt .$$
--
--   **Statement.**
--
--   1. For all $x,a\in\mathbb R$,
--   $$F_x(a\mid x)=\int_{\mathbb R}\frac1\varsigma\,q\Big(\frac s\varsigma\Big)\,F_\theta(a-s\mid x)\,ds .$$
--   2. Consequently, if $x\mapsto F_\theta(\theta\mid x)$ is decreasing for every $\theta$, then $x\mapsto F_x(a\mid x)$ is decreasing for every $a$.
--
--   The identity expresses the second-order belief as a mixture of shifted first-order beliefs with nonnegative weights given by the noise kernel. Hence the monotonicity clause of part (3) of Assumption 3 is implied by the corresponding clause of part (2) together with part (1). When Assumption 3 is checked for a concrete information structure, only the first-order monotonicity needs to be verified.
--
--   **Formalization Note.** Only nonnegativity, continuity and integrability are assumed, which is weaker than part (1) of Assumption 3. No normalization of the posterior is needed: if the normalizing constant vanished, both sides would be zero.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 5.1, Assumption 3 (parts (2) and (3)), p. 20

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

/-- Luo, arXiv:2404.18884v8, Assumption 3, p. 20: the monotonicity in part (3) (second-order beliefs decreasing in the signal) follows from the monotonicity in part (2) (first-order beliefs decreasing in the signal), via F_x(a|x) = ∫ q(s/ς)/ς F_θ(a-s|x) ds. -/
theorem assumption_3_second_order_monotone (G : RegimeGame) (ς : ℝ) (hς : 0 < ς)
    (hqc : Continuous G.q) (hpc : Continuous G.p) (hq0 : ∀ x, 0 ≤ G.q x) (hp0 : ∀ x, 0 ≤ G.p x)
    (hqb : BddAbove (Set.range G.q)) (hqi : Integrable G.q) (hpi : Integrable G.p)
    (hF : ∀ θ, Antitone (fun x => G.condCdfTheta ς x θ)) :
    (∀ x a, G.condCdfSignal ς x a = ∫ s, G.q (s / ς) / ς * G.condCdfTheta ς x (a - s)) ∧
    ∀ a, Antitone (fun x => G.condCdfSignal ς x a) := by sorry

end ReputationExit
