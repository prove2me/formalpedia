-- Prove2me | Theorems.hex_11.hex_d6.Thm_PriorAgnosticAgg_Reg_convex
-- name    : PriorAgnosticAgg.Reg_convex
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T14:41:39.081165+00:00
-- url     : https://prove2.me/theorems/11d67ec0-92b3-586d-94ec-c2b603f6f23d
-- title:
--   Worst-case regret is convex in the aggregation function
-- statement:
--   Let $\Pi$ be any class of instances $(\Theta,\pi)$, let $f,g$ be Borel measurable aggregation functions, and let $a,b\in\mathbb R$ with
--   $$\mathrm{Reg}_\Pi[f]\le a,\qquad \mathrm{Reg}_\Pi[g]\le b .$$
--   Then for every $t\in[0,1]$,
--   $$\mathrm{Reg}_\Pi\big[tf+(1-t)g\big]\le t\,a+(1-t)\,b .$$
--
--   In particular the worst-case regret $f\mapsto\mathrm{Reg}_\Pi[f]$ is convex, for $\Pi$ the general, the conditionally independent or the Blackwell-ordered class alike. Mixing two robust aggregators therefore yields a rule at least as robust as their mixture of guarantees.
--
--   **Formalization Note** $\mathrm{Reg}_\Pi[f]$ is the supremum in `EReal` of the regrets over instances in the class; the bounds $a,b$ are real numbers.
-- source:
--   arXiv:2604.24517v2, Section 2 (pp. 6-7: regret L(f|Theta,pi) and Reg_Pi[f]) together with Lemma 2.1 (p. 7, regret = E[(f - f^Bayes)^2])

import Mathlib
import Definitions.hex_cd.hex_d0.Def_PriorAgnosticAgg_Instance

universe u
open MeasureTheory Set

namespace PriorAgnosticAgg
theorem Reg_convex (f g : ℝ → ℝ → ℝ) (hf : IsAggFn f) (hg : IsAggFn g)
    (hfm : Measurable (Function.uncurry f)) (hgm : Measurable (Function.uncurry g))
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (P : Instance.{u} → Prop) (a b : ℝ)
    (hfa : Reg.{u} f P ≤ (a : EReal)) (hgb : Reg.{u} g P ≤ (b : EReal)) :
    Reg.{u} (fun x₁ x₂ => t * f x₁ x₂ + (1 - t) * g x₁ x₂) P ≤ ((t * a + (1 - t) * b : ℝ) : EReal) := by sorry
end PriorAgnosticAgg
