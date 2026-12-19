-- Prove2me | Theorems.hex_37.hex_0c.Thm_ReputationExit_stackelberg_payoff_dichotomy_log_concave_noise
-- name    : ReputationExit.stackelberg_payoff_dichotomy_log_concave_noise
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:47:38.922514+00:00
-- url     : https://prove2.me/theorems/370c6dba-1741-50fd-aa66-892e49f4a929
-- title:
--   Log-concave noise: the Stackelberg payoff explodes or vanishes at the risk-dominant threshold, for any differentiable symmetric priors
-- statement:
--   The regime's commitment payoff jumps at the risk-dominant threshold, for every log-concave noise and every family of merely differentiable symmetric priors (Luo, *Reputation in the Shadow of Exit*, Section 5.2, discussion after Theorem 2, p. 22; Assumption 3, p. 20).
--
--   **Setting.** This is the regime-change game of Section 5. The cost $\kappa$ of punishment level $c\in[0,\bar c]$ is continuous and strictly increasing with $\kappa(0)=0$ and $\kappa(\bar c)>1$. The strength $\theta$ has prior density $P_\tau$ with mean $\mu\in(0,1)$ and variance $\tau$, and signals are $x=\theta+\varsigma e$ with noise density $q$. Let $V^*_{\tau,\varsigma}$ denote the regime's lower Stackelberg payoff (discount factor $1$) in the game with punishment levels $[0,\bar c]$.
--
--   **Hypotheses.**
--
--   1. Noise: $q$ is continuous with $0<q\le Q$, integrable with $\int q=1$, symmetric, differentiable with continuous derivative $|q'|\le Q'$, and log-concave in the form $q(u_2+d)q(u_1)\le q(u_1+d)q(u_2)$ for $u_1\le u_2$, $d\ge0$. Examples are the normal and logistic densities.
--   2. Priors: for every $\tau>0$, $P_\tau$ is differentiable, strictly positive, bounded, integrable with $\int P_\tau=1$, symmetric about $\mu$, with $\int(\theta-\mu)^2P_\tau(\theta)\,d\theta=\tau$.
--
--   **Statement.**
--
--   1. If some affordable action deters at the mean, i.e. there is $c_1\in[0,\bar c]$ with $\frac1{1+c_1}<\mu$ and $\kappa(c_1)<1$, then for every $M$ there is $\bar\tau>0$ such that for each $\tau\in(0,\bar\tau)$, $V^*_{\tau,\varsigma}>M$ for all sufficiently small $\varsigma>0$.
--   2. If no affordable action deters at the mean, i.e. $\kappa(c)\ge1$ whenever $\frac1{1+c}\le\mu$, then for every $\varepsilon>0$ there is $\bar\tau>0$ such that for each $\tau\in(0,\bar\tau)$, $V^*_{\tau,\varsigma}<\varepsilon$ for all sufficiently small $\varsigma>0$.
--
--   The priors need only be differentiable: no Lipschitz or $C^1$ condition is required, because the dichotomy uses only Assumption 3, and log-concave noise supplies Assumption 3 for every such prior.
--
--   **Formalization Note.** The game is `⟨cmax, hcmax, kappa, mu, P τ, q⟩`, and `(G.fullEnv ς).lowerStackelberg 1` is $V^*_{\tau,\varsigma}$.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 5.2, p. 22 (discussion after Theorem 2); Assumption 3, p. 20

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

/-- Luo, arXiv:2404.18884v8, Section 5.2, p. 22 ("Theorem 2 highlights a stark difference between the regime's Stackelberg payoff depending on where their average regime strength [lies]"), for log-concave C¹ noise and any family of differentiable, positive, bounded, symmetric priors P τ with variance τ: as τ and then ς vanish, the regime's lower Stackelberg payoff becomes arbitrarily large if some affordable action deters at the mean, and arbitrarily small if none does. No Assumption 3 hypothesis is needed. -/
theorem stackelberg_payoff_dichotomy_log_concave_noise (q q' : ℝ → ℝ) (Q Q' : ℝ) (hqc : Continuous q) (hqpos : ∀ e, 0 < q e)
    (hqle : ∀ e, q e ≤ Q) (hqi : Integrable q) (hq1 : ∫ e, q e = 1) (hqs : ∀ e, q (-e) = q e)
    (hqd : ∀ e, HasDerivAt q (q' e) e) (hq'c : Continuous q') (hq'le : ∀ e, |q' e| ≤ Q')
    (hmlr : ∀ u1 u2 d : ℝ, u1 ≤ u2 → 0 ≤ d → q (u2 + d) * q u1 ≤ q (u1 + d) * q u2)
    (cmax : ℝ) (hcmax : 0 < cmax) (kappa : ℝ → ℝ) (mu : ℝ)
    (hκ : ContinuousOn kappa (Set.Icc 0 cmax) ∧ StrictMonoOn kappa (Set.Icc 0 cmax) ∧
      kappa 0 = 0 ∧ 1 < kappa cmax)
    (hmu : mu ∈ Set.Ioo (0 : ℝ) 1) (P : ℝ → ℝ → ℝ)
    (hprior : ∀ τ > 0, Differentiable ℝ (P τ) ∧ (∀ θ, 0 < P τ θ) ∧ BddAbove (Set.range (P τ)) ∧
      Integrable (P τ) ∧ ∫ θ, P τ θ = 1 ∧ (∀ x, P τ (mu + x) = P τ (mu - x)) ∧
      Integrable (fun θ => (θ - mu) ^ 2 * P τ θ) ∧ ∫ θ, (θ - mu) ^ 2 * P τ θ = τ) :
    ((∃ c1 ∈ Set.Icc 0 cmax, 1 / (1 + c1) < mu ∧ kappa c1 < 1) →
      ∀ M : ℝ, ∃ τbar > 0, ∀ τ ∈ Set.Ioo (0 : ℝ) τbar,
        let G : RegimeGame := ⟨cmax, hcmax, kappa, mu, P τ, q⟩
        ∃ ς0 > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ς0, M < (G.fullEnv ς).lowerStackelberg 1) ∧
    ((∀ c ∈ Set.Icc 0 cmax, 1 / (1 + c) ≤ mu → 1 ≤ kappa c) →
      ∀ ε > 0, ∃ τbar > 0, ∀ τ ∈ Set.Ioo (0 : ℝ) τbar,
        let G : RegimeGame := ⟨cmax, hcmax, kappa, mu, P τ, q⟩
        ∃ ς0 > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ς0, (G.fullEnv ς).lowerStackelberg 1 < ε) := by sorry

end ReputationExit
