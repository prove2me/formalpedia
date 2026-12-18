-- Prove2me | Theorems.hex_42.hex_e6.Thm_PriorAgnosticAgg_ci_regret_le_of_binRegret_le
-- name    : PriorAgnosticAgg.ci_regret_le_of_binRegret_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:10:14.432499+00:00
-- url     : https://prove2.me/theorems/42e68c65-d96b-51db-8e47-ecac0e019bbc
-- title:
--   Reduction to binary signals at a fixed prior
-- statement:
--   Fix a state space $\Theta=\{\theta_1,\theta_2\}$ with $0\le\theta_1\le\theta_2\le1$. Let $f$ be a Borel aggregation function mapping $[0,1]^2$ into $[0,1]$, and let $c\in\mathbb R$. Let $\pi$ be a conditionally independent information structure on $\Theta$, on arbitrary measurable signal spaces, with prior $\lambda=\Pr_\pi[\theta=\theta_2]$. Suppose that for all signal probabilities $u_1,v_1,u_2,v_2\in[0,1]$,
--   $$\mathrm{binRegret}(f;\theta_1,\theta_2,\lambda,u_1,v_1,u_2,v_2)\le c .$$
--   Here $\mathrm{binRegret}$ is the regret of $f$ on the conditionally independent structure with binary signals, prior $\lambda$, and $u_i=\Pr[s_i=1\mid\theta_1]$, $v_i=\Pr[s_i=1\mid\theta_2]$. Then
--   $$L(f\mid\Theta,\pi)\le c .$$
--
--   This is the reduction of Lemma 3.3 of the source, stated at a fixed prior and combined with the explicit form of the binary-signal regret used in the proof of Theorem 3.2. It reduces any upper bound on the worst-case regret over conditionally independent structures to a bound on an explicit function of seven real parameters. Keeping the prior fixed also covers aggregators that depend on the prior mean, as in Proposition 5.3.
-- source:
--   Chen, Peng, Tang, Prior-Agnostic Robust Forecast Aggregation, arXiv:2604.24517v2: Lemma 3.3 (p. 10) and the proof of Theorem 3.2 (pp. 11-12); the proof of Proposition 5.3 (pp. 23-24) invokes the same reduction

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret

universe u
namespace PriorAgnosticAgg

open MeasureTheory

/-- Reduction to binary signals at a fixed prior (arXiv:2604.24517v2, Lemma 3.3 and the proof of
Theorem 3.2, pp. 10-12): if a Borel aggregation function `f` has regret at most `c` on every
conditionally independent binary-signal structure with state space `{θ₁, θ₂}` and prior
`λ = Pr[θ = θ₂]`, then its regret is at most `c` on every conditionally independent structure with
that state space and that prior, on arbitrary signal spaces. -/
theorem ci_regret_le_of_binRegret_le (f : ℝ → ℝ → ℝ) (hf : IsAggFn f)
    (hfm : Measurable (Function.uncurry f)) (I : Instance.{u}) (hCI : I.IsCI) (c : ℝ)
    (hc : ∀ u₁ ∈ Set.Icc (0:ℝ) 1, ∀ v₁ ∈ Set.Icc (0:ℝ) 1, ∀ u₂ ∈ Set.Icc (0:ℝ) 1,
      ∀ v₂ ∈ Set.Icc (0:ℝ) 1,
        binRegret f I.θ₁ I.θ₂ (I.law.real {p | p.1 = true}) u₁ v₁ u₂ v₂ ≤ c) :
    regret f I ≤ c := by sorry

end PriorAgnosticAgg
