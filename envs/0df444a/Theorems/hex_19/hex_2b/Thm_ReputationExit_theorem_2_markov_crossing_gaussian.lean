-- Prove2me | Theorems.hex_19.hex_2b.Thm_ReputationExit_theorem_2_markov_crossing_gaussian
-- name    : ReputationExit.theorem_2_markov_crossing_gaussian
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T15:00:23.242533+00:00
-- url     : https://prove2.me/theorems/192b37e4-899d-52c1-aae4-8505c31d3d4c
-- title:
--   Theorem 2 single crossing for normal priors
-- statement:
--   This is the single-crossing step of Theorem 2 for the paper's leading example: normal priors $P_\tau = N(\mu, \tau)$ (footnote 21, p. 20, "it nests normal-normal information structures").
--
--   Let $\kappa$ satisfy the standing cost assumptions and let $c^* \neq 0$. Suppose the prior family is normal: $P_\tau$ is the density of $N(\mu,\tau)$ for every $\tau > 0$. Then there are $\bar\tau > 0$ and $\bar\varsigma(\tau) > 0$ with $\bar\varsigma(\tau) \to 0$ as $\tau \to 0^+$ such that the following holds. Take any $\tau \in (0,\bar\tau)$ and any $\varsigma \in (0,\bar\varsigma(\tau))$, for any noise density $q$. Suppose Assumption 3 holds at $\varsigma$, $\operatorname{var}(\theta) = \tau$, $c^* \in c^*(0)$ and $\tfrac{1}{1+c^*} < \mu$. Then the cutoff gain $\Phi(y) = U(c^*, y, y)$ changes sign exactly once: there is $x^*$ with
--   $$\Phi(y) > 0 \text{ for } y < x^*, \qquad \Phi(y) < 0 \text{ for } y > x^* .$$
--
--   This is the open target `theorem_2_markov_crossing` restricted to normal priors.
-- source:
--   Reputation in the Shadow of Exit (mission resource), Theorem 2 (p. 22) and its proof (p. 36), specialized to the normal priors of footnote 21 (p. 20)

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime

set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology ProbabilityTheory

theorem theorem_2_markov_crossing_gaussian (cmax : ℝ) (hcmax : 0 < cmax)
    (kappa q : ℝ → ℝ) (mu cstar : ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hcstar : cstar ≠ 0) (P : ℝ → ℝ → ℝ)
    (hP : ∀ τ > 0, P τ = gaussianPDFReal mu τ.toNNReal) :
    ∃ τbar > 0, ∃ ςbar : ℝ → ℝ,
      (∀ τ ∈ Set.Ioo (0 : ℝ) τbar, 0 < ςbar τ) ∧ Tendsto ςbar (𝓝[>] 0) (𝓝 0) ∧
      ∀ τ ∈ Set.Ioo (0 : ℝ) τbar, ∀ ς : ℝ,
        let G : RegimeGame := ⟨cmax, hcmax, kappa, mu, P τ, q⟩
        G.Assumption3 ς → Integrable (fun θ => (θ - mu) ^ 2 * P τ θ) →
        G.variance = τ → 0 < ς → ς < ςbar τ →
        cstar ∈ G.cstarZero →
        (1 / (1 + cstar) < mu → ∃ xs : ℝ,
          (∀ y < xs, 0 < G.gain ς cstar (RegimeGame.cutoff y).1 y) ∧
          (∀ y, xs < y → G.gain ς cstar (RegimeGame.cutoff y).1 y < 0)) := by sorry
