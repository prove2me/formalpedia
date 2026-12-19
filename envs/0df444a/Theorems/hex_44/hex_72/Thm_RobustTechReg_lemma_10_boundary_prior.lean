-- Prove2me | Theorems.hex_44.hex_72.Thm_RobustTechReg_lemma_10_boundary_prior
-- name    : RobustTechReg.lemma_10_boundary_prior
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T13:36:29.73301+00:00
-- url     : https://prove2.me/theorems/44725354-907f-561e-9f29-466ed139907b
-- title:
--   Lemma 10 at a boundary prior $\mu_0\in\{0,1\}$
-- statement:
--   This is Lemma 10 of the source in the degenerate case where the prior is $0$ or $1$.
--
--   Let $\mathcal L$ be a technology space with top level $L$ and bottom level $\underline l$. Let $v$ be a principal payoff and $g$ a strictly increasing convex function. Write $U=g\circ v$ for the agent's payoff and $\mu^*(l)=\mu^*_U(l)$ for the belief threshold, with $\mu^*(L)=1$. If $\mu_0\in\{0,1\}$, then Nature's problem
--
--   $$
--   \inf_{f}\int V(\mu,l)\,f(d\mu,dl)\quad\text{s.t. [Martingale], [OC-C], [OC-S]}
--   $$
--
--   has a solution $f$ in the set $E$ of direct and extremal distributions, i.e. $\operatorname{supp} f\subseteq(\{0,\mu^*(l)\}\times[0,L))\cup(\{0,1\}\times\{L\})$.
--
--   The solutions are explicit: for $\mu_0=0$, $f=\delta_{(0,\underline l)}$, since the agent's payoff $U(0,\cdot)$ is strictly decreasing and [OC-C] at $s=\underline l$ forbids any continuation. For $\mu_0=1$, $f=\delta_{(1,L)}$, since $\mu^*(l)<1$ for every $l<L$. In both cases the solution is the unique feasible distribution.
--
--   **Formalization Note** $V$ is `v.ind`, $U$ is `(v.comp g).ind`, (N*) is `SolvesNStar`, and $E$ is `IsDirectExtremal`. The statement covers every technology space, finite or continuous. The weak-optimism path hypotheses of Lemma 10 are not needed.
-- source:
--   Koh–Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, Appendix B.1, p. 74, Lemma 10 (problem (N*) p. 73, set E p. 74)

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_d3.hex_47.Def_RobustTechReg_InducesWeakOptimism
import Definitions.hex_38.hex_10.Def_RobustTechReg_SolvesNStar

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg
theorem lemma_10_boundary_prior (L : TechSpace) (μ₀ : ℝ) (hμ₀ : μ₀ = 0 ∨ μ₀ = 1) (v : StatePayoff)
    (hv : IsPrincipalPayoff v) (g : ℝ → ℝ) (hg : StrictMono g) (hgc : ConvexOn ℝ Set.univ g) :
    ∃ f : Measure (ℝ × ℝ), IsDirectExtremal L (v.comp g) f ∧ SolvesNStar L μ₀ v (v.comp g) f := by sorry
end RobustTechReg
