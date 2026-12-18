-- Prove2me | Theorems.hex_12.hex_b3.Thm_UnanimousConsent_proposition_2
-- name    : UnanimousConsent.proposition_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:54:08.028462+00:00
-- url     : https://prove2.me/theorems/12b36d38-7385-5fc0-9d10-c248de9ad7a8
-- title:
--   Proposition 2 — richer action space: every trustworthy test is weakly improved by a binary one proposing under one signal
-- statement:
--   **Proposition 2.** When the agent has a richer action space (Section 6.1: actions $a\in A\subseteq[0,\infty)$, $0\in A$, principal payoff $u(\theta)a$, agent payoff $\tilde v(\theta,\lambda,a)$ with $\tilde v(\theta,\lambda,0)=0$, linear and strictly increasing in $\theta$, supermodular in $(\theta,a)$; optimal actions $a^*(\mu,\lambda)$ weakly increasing in the posterior mean $\mu$), it is without loss of optimality for the principal to adopt a binary test and propose the project only under one of the two realizable signals.
--
--   Formally: for every trustworthy outcome $(\tau,P)$ there is a trustworthy outcome $(\tau',P')$ with at most two realizable signals, proposing under at most one of them, with $V(\tau',P')\ge V(\tau,P)$, where payoffs use the expected action $E_\lambda[a^*(\mu(\psi),\lambda)]$ in place of the acceptance probability.
--
--   Differences from the source:
--   - encoding: Θ = [−1, 1], G continuous with pdf g, u and v bounded with inf u < 0 < sup u and inf_θ v(θ, λ) < 0 < sup_θ v(θ, λ) → Env.Standing: G a probability measure on ℝ with G(ℝ ∖ Θ) = 0 and G ≪ Lebesgue; u bounded on Θ, v bounded on Θ × Λ, both measurable; some state with u < 0 and some with u > 0 (same for v(·, λ), λ ∈ Λ); reason: the same instances: for bounded functions the inf/sup sign conditions are the existence of such states; measurability is implicit in the paper
--   - reading: a test is (S, σ) with S compact and σ : Θ → Δ(S) measurable, used interchangeably with its posterior distribution (p. 7) → a Bayes-plausible probability measure τ on posteriors (Borel probability measures on ℝ); realizable signals are the support of τ, and (IC-P) is imposed on all pairs of them; reason: the paper uses the posterior formulation interchangeably (p. 7); Definition 1 quantifies over all signals of S
--   - generalization: the principal proposes after signal s iff E_ψ(s)[u] ≥ 0, as in U_t (p. 10) → an outcome carries a Borel proposal set P; trustworthiness forces Π ≥ 0, so P ⊆ {m_u ≥ 0} wherever the proposal is accepted; reason: taking P = {m_u ≥ 0} gives exactly the paper's U_t and Definition 1, so the hypothesis class contains the source's; other choices at m_u = 0 are equilibria of the principal-preferred selection (p. 9)
--   - reading: "propose the project only under one of the two signals", with the principal-preferred equilibrium selected (p. 9) → the improved outcome comes with its own proposal set P′, and P′ meets the realizable signals in at most one point; reason: with P′ forced to {m_u ≥ 0}, a null signal with m_u = 0 would also be proposed on; the free tie choice is the principal-preferred selection
--   - reading: ṽ strictly increases and is linear in θ → affine in θ for every (λ, a), strictly increasing for a ∈ A with a > 0; reason: ṽ(θ, λ, 0) = 0 is constant in θ; the paper's example (θ + λ)a − a²/2 is affine
--   - reading: a*(µ, λ), the optimal action, weakly increasing in µ (derived from supermodularity) → any selection a*(µ, λ) of optimal actions, weakly increasing in µ ∈ Θ; reason: the paper presupposes an optimal action and derives monotonicity; the statement holds for each monotone selection
--   - encoding: E_λ[a*(µ, λ)] → a*(µ, ·) is F-integrable for µ ∈ Θ; reason: only excludes cases where the expected action, hence the payoffs, are undefined (+∞)
--   - encoding: off-path proposal → the agent plays a = 0 (pessimism, footnote 14); reason: the baseline equilibrium concept
--   - reading: "without loss of optimality" → every trustworthy outcome is weakly improved; reason: as in Theorem 1
-- source:
--   Li and Xu, Learning and Communication Towards Unanimous Consent, arXiv:2405.18521v3, Proposition 2, p. 23 (PDF 24)

import Mathlib
import Definitions.hex_e2.hex_58.Def_UnanimousConsent_Model
import Definitions.hex_9d.hex_89.Def_UnanimousConsent_Tests
import Definitions.hex_5d.hex_ec.Def_UnanimousConsent_Outcomes
import Definitions.hex_f0.hex_36.Def_UnanimousConsent_RichAction

open MeasureTheory Set

namespace UnanimousConsent

/-- **Proposition 2** (arXiv:2405.18521v3, p. 23). When the agent has a richer action space, it
is without loss of optimality for the principal to adopt a binary test and propose the project
only under one of the two realizable signals: every trustworthy outcome is weakly improved by a
trustworthy outcome with at most two realizable signals that proposes under at most one of
them. -/
theorem proposition_2 (R : RichEnv) (hR : R.Standing) (τ : Measure Posterior)
    (P : Set Posterior) (hτ : IsTest R.G τ) (hP : MeasurableSet P) (htr : R.IsTrustworthy τ P) :
    ∃ τ' P', IsTest R.G τ' ∧ MeasurableSet P' ∧ R.IsTrustworthy τ' P' ∧ IsBinary τ' ∧
      (P' ∩ realizable τ').encard ≤ 1 ∧ R.value τ P ≤ R.value τ' P' := by sorry

end UnanimousConsent
