-- Prove2me | Theorems.hex_11.hex_c5.Thm_PriorAgnosticAgg_regret_of_equal_states
-- name    : PriorAgnosticAgg.regret_of_equal_states
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T12:42:43.85814+00:00
-- url     : https://prove2.me/theorems/11c538ff-069d-53bb-8951-e3127e051839
-- title:
--   Degenerate state space $\theta_1=\theta_2$: regret is $(f(\theta_1,\theta_1)-\theta_1)^2$
-- statement:
--   This is the degenerate case $\Delta=\theta_2-\theta_1=0$ in the proof of Lemma 3.3.
--
--   Let $\Theta=\{\theta_1,\theta_2\}$ with $\theta_1=\theta_2$, and let $\pi$ be any information structure with any prior. Then the state is almost surely the constant $\theta_1$. Consequently:
--   1. expert 1's report $x_1=\mathbb E[\theta\mid s_1]$ equals $\theta_1$ almost surely;
--   2. expert 2's report $x_2=\mathbb E[\theta\mid s_2]$ equals $\theta_1$ almost surely;
--   3. the omniscient forecast $f^{\mathrm{Bayes}}=\mathbb E[\theta\mid s_1,s_2]$ equals $\theta_1$ almost surely;
--   4. for every Borel measurable aggregation function $f:[0,1]^2\to[0,1]$,
--   $$L(f\mid\Theta,\pi)=\big(f(\theta_1,\theta_1)-\theta_1\big)^2 .$$
--
--   In the paper this case is dismissed as trivial ("the prior distribution is degenerate and $f^{\mathrm{Bayes}}\equiv\theta_1$"). The normalization $\theta=\theta_1+\Delta\delta$ used in the rest of the proof requires $\Delta>0$.
--
--   **Formalization Note** Regret is `regret f I`, and the reports and Bayes forecast are the conditional expectations `I.report₁`, `I.report₂`, `I.bayes`.
-- source:
--   arXiv:2604.24517v2, proof of Lemma 3.3, case Δ = 0, p. 10

import Mathlib
import Definitions.hex_cd.hex_d0.Def_PriorAgnosticAgg_Instance

universe u
open MeasureTheory

namespace PriorAgnosticAgg
theorem regret_of_equal_states (f : ℝ → ℝ → ℝ) (hf : IsAggFn f)
    (hfm : Measurable (Function.uncurry f)) (I : Instance.{u}) (hΔ : I.θ₁ = I.θ₂) :
    I.report₁ =ᵐ[I.law] (fun _ => I.θ₁) ∧ I.report₂ =ᵐ[I.law] (fun _ => I.θ₁) ∧
    I.bayes =ᵐ[I.law] (fun _ => I.θ₁) ∧ regret f I = (f I.θ₁ I.θ₁ - I.θ₁) ^ 2 := by sorry
end PriorAgnosticAgg
