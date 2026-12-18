-- Prove2me | Theorems.hex_10.hex_48.Thm_ReputationExit_phi_laplace
-- name    : ReputationExit.phi_laplace
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:26:03.190405+00:00
-- url     : https://prove2.me/theorems/10489683-66d9-5078-9c86-b9237cfc9955
-- title:
--   Laplacian limit of the cutoff gain: $\Phi_\varsigma(c,y)\approx 1-(1+c)\hat\theta_\varsigma(y)$
-- statement:
--   Consider the regime-change global game of Section 5. The prior density $p$ and the noise density $q$ are continuous, strictly positive and bounded, $p$ is integrable, and $q$ is a probability density. For a signal cutoff $y$, let $\hat\theta_\varsigma(y)$ be the critical state of the cutoff profile $\mathbf 1\{\cdot<y\}$ at noise level $\varsigma$. Let
--
--   $$
--   \Phi_\varsigma(c,y)=U\bigl(c,\mathbf 1\{\cdot<y\},y\bigr)
--   $$
--
--   be the gain from attacking of the marginal dissident who observes exactly the cutoff signal. Then for every compact interval $[a,b]$ and every $\varepsilon>0$ there is $\varsigma_0>0$ such that for every $\varsigma\in(0,\varsigma_0)$ at which Assumption 3 holds, every cost $c$ and every $y\in[a,b]$,
--
--   $$
--   \Bigl|\,\Phi_\varsigma(c,y)-\bigl(1-(1+c)\,\hat\theta_\varsigma(y)\bigr)\Bigr|\le|1+c|\,\varepsilon .
--   $$
--
--   The marginal dissident's belief that the regime falls is approximately $1-\hat\theta$, because the critical state solves $\hat\theta=Q((y-\hat\theta)/\varsigma)$ and the posterior is approximately Laplacian. Consequently every zero $x^*$ of $\Phi_\varsigma(c,\cdot)$ in $[a,b]$ has critical state within $\varepsilon$ of the risk-dominant threshold $\frac1{1+c}$ (for $c>-1$). This is the convergence $\theta^*(c)\to\frac1{1+c}$ invoked at the start of the proof of Theorem 2 (p. 36 of the source).
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Proof of Theorem 2, p. 36 (θ*(c) = 1/(1+c) in the limit ς → 0; lim x*(c*) = 1/(1+c*) by Frankel et al. 2003)

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime

set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

theorem phi_laplace (G : RegimeGame) (hqc : Continuous G.q)
    (hpc : Continuous G.p) (hqpos : ∀ x, 0 < G.q x) (hppos : ∀ x, 0 < G.p x)
    (hqb : BddAbove (Set.range G.q)) (hpb : BddAbove (Set.range G.p))
    (hqi : Integrable G.q) (hq1 : ∫ x, G.q x = 1) (hpi : Integrable G.p)
    (a b : ℝ) (hab : a ≤ b) {ε : ℝ} (hε : 0 < ε) :
    ∃ ς0 > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ς0, G.Assumption3 ς →
      ∀ θh : ℝ → ℝ, (∀ k θ, θ ≤ G.attackMass ς (RegimeGame.cutoff k).1 θ ↔ θ ≤ θh k) →
      ∀ c : ℝ, ∀ y ∈ Set.Icc a b,
        |G.gain ς c (RegimeGame.cutoff y).1 y - (1 - (1 + c) * θh y)| ≤ |1 + c| * ε := by sorry
