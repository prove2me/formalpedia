-- Prove2me | Theorems.hex_26.hex_3c.Thm_ReputationExit_cutoff_gain_continuous
-- name    : ReputationExit.cutoff_gain_continuous
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:06:38.581583+00:00
-- url     : https://prove2.me/theorems/263c2587-dcfd-5023-9a33-c2cc398b316d
-- title:
--   Continuity of the posterior CDF, the critical state, and the cutoff gain $\Phi(c,x)$
-- statement:
--   Consider the regime-change global game of Section 5 at noise level $\varsigma>0$ satisfying Assumption 3. Let $F_\theta(t\mid x)$ be the posterior CDF of the strength given the signal $x$, and for each signal cutoff $k$ let $\hat\theta(k)$ be the critical state of the cutoff profile $\mathbf 1\{\cdot<k\}$: the regime falls exactly when $\theta\le\hat\theta(k)$. Then:
--
--   1. $(t,x)\mapsto F_\theta(t\mid x)$ is jointly continuous on $\mathbb R^2$;
--   2. the critical state $k\mapsto\hat\theta(k)$ is continuous;
--   3. for every cost $c$ and cutoff $k$, the gain $x\mapsto U(c,\mathbf 1\{\cdot<k\},x)$ is continuous;
--   4. for every cost $c$, the diagonal gain
--   $$
--   \Phi(c,x)=U\bigl(c,\mathbf 1\{\cdot<x\},x\bigr)=(1+c)\,F_\theta\bigl(\hat\theta(x)\mid x\bigr)-c
--   $$
--   of a dissident at the cutoff signal itself is continuous in $x$.
--
--   The equilibrium cutoff $x^*(c)$ of Proposition 5 is a zero of $\Phi(c,\cdot)$ (the indifference condition $U_i(c,x^*(c),x^*(c))=0$, p. 35 of the source). The continuity statements are the analytic ingredients behind the existence of this zero and behind the continuity of $\theta^*$ used in the proof of Theorem 2 (p. 36).
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Proof of Proposition 5, p. 35 (U_i(c,x*(c),x*(c)) = 0; Φ(c,x) = U_i(c,x,x)) and Proof of Theorem 2, p. 36 ("θ*(c) is continuous")

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime

set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

theorem cutoff_gain_continuous (G : RegimeGame) {ς : ℝ} (hς : 0 < ς)
    (hA3 : G.Assumption3 ς)
    (θh : ℝ → ℝ) (hθh : ∀ k θ, θ ≤ G.attackMass ς (RegimeGame.cutoff k).1 θ ↔ θ ≤ θh k) :
    Continuous (fun z : ℝ × ℝ => G.condCdfTheta ς z.2 z.1) ∧ Continuous θh ∧
    (∀ c k, Continuous (fun x => G.gain ς c (RegimeGame.cutoff k).1 x)) ∧
    (∀ c, Continuous (fun x => G.gain ς c (RegimeGame.cutoff x).1 x)) := by sorry
