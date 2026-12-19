-- Prove2me | Theorems.hex_2b.hex_99.Thm_ReputationExit_signal_cdf_concentration
-- name    : ReputationExit.signal_cdf_concentration
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T16:13:25.975255+00:00
-- url     : https://prove2.me/theorems/2b992fa8-39ab-5396-9ee2-1049e246a471
-- title:
--   Signals concentrate on the state as noise vanishes
-- statement:
--   As the noise vanishes, the distribution of a dissident's signal concentrates on the true state. This is the first step of the proof of Theorem 2.
--
--   Let $q$ be an integrable noise density with $\int q = 1$, and let signals be $x = \theta + \varsigma\varepsilon$ with $\varepsilon \sim q$. Write
--   $$F_x(t\mid\theta) = P(x < t \mid \theta) = \int \mathbf 1\{\theta + \varsigma e < t\}\, q(e)\, de$$
--   for the conditional distribution of a signal given the state. This is also the aggregate attack at $\theta$ when every dissident uses the cutoff strategy $\mathbf 1\{x < t\}$. Then, as $\varsigma \to 0^+$,
--   $$F_x(t\mid\theta) \longrightarrow \begin{cases} 1 & \text{if } \theta < t, \\ 0 & \text{if } \theta > t. \end{cases}$$
--
--   That is, $F_x(\cdot\mid\theta)$ converges to the point mass $\delta_\theta$. The paper combines this with continuity of the critical state $\theta^*(c)$ to identify the limit $\theta^*(c) = \tfrac{1}{1+c}$.
-- source:
--   Reputation in the Shadow of Exit (mission resource), Appendix, proof of Theorem 2, p. 36: "because F_x(·|θ) converges to δ_θ as ς → 0 (people become extremely sure about the state)"

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime

set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

theorem signal_cdf_concentration (G : RegimeGame) (hqi : Integrable G.q)
    (hq1 : ∫ x, G.q x = 1) (t θ : ℝ) :
    (θ < t → Tendsto (fun ς => G.attackMass ς (RegimeGame.cutoff t).1 θ) (𝓝[>] 0) (𝓝 1)) ∧
    (t < θ → Tendsto (fun ς => G.attackMass ς (RegimeGame.cutoff t).1 θ) (𝓝[>] 0) (𝓝 0)) := by sorry
