-- Prove2me | Theorems.hex_0e.hex_80.Thm_PriorAgnosticAgg_binRegret_fAlpha_symmetries
-- name    : PriorAgnosticAgg.binRegret_fAlpha_symmetries
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T15:45:15.766552+00:00
-- url     : https://prove2.me/theorems/0e80927e-e38a-5949-bbe4-aa986a76f76b
-- title:
--   Symmetries of the regret of $f_\alpha$ on binary-signal structures
-- statement:
--   The log-odds aggregator $f_\alpha$ of Definition 3.1 is symmetric, $f_\alpha(x_1,x_2)=f_\alpha(x_2,x_1)$, and self-dual, $f_\alpha(1-x_1,1-x_2)=1-f_\alpha(x_1,x_2)$ on $[0,1]^2$. Consequently, its regret $L(f_\alpha\mid\Theta,\pi)$ on the conditionally independent binary-signal structures of the proof of Theorem 3.2 is invariant under two symmetries of the seven parameters $(\theta_1,\theta_2,\lambda,u_1,v_1,u_2,v_2)$. For all $\alpha$, all $\theta_1,\theta_2\in[0,1]$ and all $\lambda,u_i,v_i\in[0,1]$:
--
--   1. **exchange of experts:** $L(f_\alpha\mid\theta_1,\theta_2,\lambda;(u_2,v_2),(u_1,v_1))=L(f_\alpha\mid\theta_1,\theta_2,\lambda;(u_1,v_1),(u_2,v_2))$;
--   2. **outcome relabelling:** $L(f_\alpha\mid1-\theta_2,1-\theta_1,1-\lambda;(v_1,u_1),(v_2,u_2))=L(f_\alpha\mid\theta_1,\theta_2,\lambda;(u_1,v_1),(u_2,v_2))$.
--
--   These symmetries reduce the domain of the seven-variable worst-case programs behind Theorem 3.2 and Proposition 3.5 (for example, one may assume $\lambda\le\tfrac12$). The known-state case $\theta_1=0$, $\theta_2=1$ is mapped to itself.
--
--   **Formalization Note** $L(f\mid\Theta,\pi)$ for binary-signal structures is the mission's definition `binRegret f θ₁ θ₂ λ u₁ v₁ u₂ v₂`, with $u_i=\Pr[s_i=\mathrm H\mid\theta_1]$ and $v_i=\Pr[s_i=\mathrm H\mid\theta_2]$. $f_\alpha$ is `fAlpha`.
-- source:
--   arXiv:2604.24517v2, proof of Theorem 3.2 (seven-variable program for L(f|Θ,π) on binary-signal CI structures), pp. 11-12; Definition 3.1, p. 8

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha

namespace PriorAgnosticAgg
theorem binRegret_fAlpha_symmetries (α θ₁ θ₂ lam u₁ v₁ u₂ v₂ : ℝ) (hθ₁ : θ₁ ∈ Set.Icc (0:ℝ) 1)
    (hθ₂ : θ₂ ∈ Set.Icc (0:ℝ) 1) (hlam : lam ∈ Set.Icc (0:ℝ) 1)
    (hu₁ : u₁ ∈ Set.Icc (0:ℝ) 1) (hv₁ : v₁ ∈ Set.Icc (0:ℝ) 1) (hu₂ : u₂ ∈ Set.Icc (0:ℝ) 1)
    (hv₂ : v₂ ∈ Set.Icc (0:ℝ) 1) :
    binRegret (fAlpha α) θ₁ θ₂ lam u₂ v₂ u₁ v₁ = binRegret (fAlpha α) θ₁ θ₂ lam u₁ v₁ u₂ v₂ ∧
    binRegret (fAlpha α) (1 - θ₂) (1 - θ₁) (1 - lam) v₁ u₁ v₂ u₂
      = binRegret (fAlpha α) θ₁ θ₂ lam u₁ v₁ u₂ v₂ := by sorry
end PriorAgnosticAgg
