-- Prove2me | Theorems.hex_29.hex_02.Thm_PriorAgnosticAgg_binRegret_flip
-- name    : PriorAgnosticAgg.binRegret_flip
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T15:45:15.662062+00:00
-- url     : https://prove2.me/theorems/2902415f-baa1-5fb8-b0fb-19005c9c1105
-- title:
--   Binary-signal regret is invariant under outcome relabelling $\omega\mapsto1-\omega$
-- statement:
--   Let $L(f\mid\Theta,\pi)$ denote the regret of an aggregation function $f$ on the conditionally independent binary-signal structure of the proof of Theorem 3.2. That structure has state space $\{\theta_1,\theta_2\}$, prior $\Pr[\theta=\theta_2]=\lambda$, and signal probabilities $u_i=\Pr[s_i=\mathrm H\mid\theta_1]$ and $v_i=\Pr[s_i=\mathrm H\mid\theta_2]$.
--
--   Relabelling the outcome, $\omega\mapsto1-\omega$, maps the states to $1-\theta_2\le1-\theta_1$ and swaps their roles: the new low state $1-\theta_2$ has prior $1-\lambda$, and each signal's likelihood pair $(u_i,v_i)$ becomes $(v_i,u_i)$. Every report $x$ becomes $1-x$, and so does the Bayesian forecast. The regret is invariant once the aggregator is conjugated accordingly. For every $f$, every $\lambda,u_i,v_i\in[0,1]$ and all $\theta_1,\theta_2$,
--   $$L\big((x_1,x_2)\mapsto1-f(1-x_1,1-x_2)\;\big|\;1-\theta_2,1-\theta_1,1-\lambda;(v_1,u_1),(v_2,u_2)\big)=L\big(f\;\big|\;\theta_1,\theta_2,\lambda;(u_1,v_1),(u_2,v_2)\big).$$
--   For a self-dual aggregator ($f(1-x_1,1-x_2)=1-f(x_1,x_2)$, which $f_\alpha$ satisfies), the worst-case search may therefore be restricted to half of the parameter space.
--
--   **Formalization Note** $L(f\mid\Theta,\pi)$ for binary-signal structures is the mission's definition `binRegret f θ₁ θ₂ λ u₁ v₁ u₂ v₂`, with $u_i=\Pr[s_i=\mathrm H\mid\theta_1]$ and $v_i=\Pr[s_i=\mathrm H\mid\theta_2]$.
-- source:
--   arXiv:2604.24517v2, proof of Theorem 3.2 (seven-variable program for L(f|Θ,π) on binary-signal CI structures), pp. 11-12

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret

namespace PriorAgnosticAgg
theorem binRegret_flip (f : ℝ → ℝ → ℝ) (θ₁ θ₂ lam u₁ v₁ u₂ v₂ : ℝ) (hlam : lam ∈ Set.Icc (0:ℝ) 1)
    (hu₁ : u₁ ∈ Set.Icc (0:ℝ) 1) (hv₁ : v₁ ∈ Set.Icc (0:ℝ) 1) (hu₂ : u₂ ∈ Set.Icc (0:ℝ) 1)
    (hv₂ : v₂ ∈ Set.Icc (0:ℝ) 1) :
    binRegret (fun x₁ x₂ => 1 - f (1 - x₁) (1 - x₂)) (1 - θ₂) (1 - θ₁) (1 - lam) v₁ u₁ v₂ u₂
      = binRegret f θ₁ θ₂ lam u₁ v₁ u₂ v₂ := by sorry
end PriorAgnosticAgg
