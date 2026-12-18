-- Prove2me | Theorems.hex_0f.hex_65.Thm_PriorAgnosticAgg_RegBO_le_of_two_point
-- name    : PriorAgnosticAgg.RegBO_le_of_two_point
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:51:55.225659+00:00
-- url     : https://prove2.me/theorems/0f65f806-269f-5a33-be35-41519a87341f
-- title:
--   Blackwell-ordered regret reduces to two-point martingale splits
-- statement:
--   Let $f:[0,1]^2\to[0,1]$ be a Borel aggregation function and $c\in\mathbb R$. Suppose that for every forecast $y\in[0,1]$ and every split of $y$ into two forecasts $a,b\in[0,1]$ with weights $\alpha,1-\alpha$ and mean $\alpha a+(1-\alpha)b=y$,
--   $$\alpha\,\bigl(f(y,a)-a\bigr)^2+(1-\alpha)\,\bigl(f(y,b)-b\bigr)^2\le c
--   \qquad\text{and}\qquad
--   \alpha\,\bigl(f(a,y)-a\bigr)^2+(1-\alpha)\,\bigl(f(b,y)-b\bigr)^2\le c.$$
--   Then the worst-case regret of $f$ over Blackwell-ordered information structures (unknown state space $\Theta=\{\theta_1,\theta_2\}\subseteq[0,1]$, unknown prior, either expert possibly the better informed) satisfies
--   $$\mathrm{Reg}_{\Pi_{BO}}[f]\le c.$$
--
--   This is the reduction step in the upper-bound proof of Corollary 4.1. When expert $2$ is better informed, the omniscient forecast equals $x_2$, so by Lemma 2.1 the regret is $\mathbb E[(f(x_1,x_2)-x_2)^2]$ (Eq. (8)). The pair $(x_1,x_2)$ is a two-step martingale with values in $[0,1]$, whatever the state values are, and the extreme points of such martingales split $x_1=y$ into two values. The second condition covers the case where expert $1$ is better informed.
-- source:
--   Chen, Peng, Tang, Prior-Agnostic Robust Forecast Aggregation, arXiv:2604.24517v2, proof of Corollary 4.1 (upper bound), Eq. (8), pp. 17-18; Arieli, Babichenko, Smorodinsky 2018, Robust Forecast Aggregation, arXiv:1710.02838, proof of Theorem 1 (two-step martingales, extreme points M_{x,y,z})

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses

universe u
namespace PriorAgnosticAgg

/-- Reduction of the Blackwell-ordered regret to two-step martingale extreme points (arXiv:2604.24517v2,
proof of Corollary 4.1, Eq. (8), p. 18; Arieli, Babichenko and Smorodinsky 2018, proof of Theorem 1):
if every split of a forecast `y ∈ [0,1]` into two forecasts `a, b ∈ [0,1]` with mean `y` gives expected
squared distance between `f` and the finer forecast at most `c` (with either expert as the finer one),
then `Reg_{Π_BO}[f] ≤ c`. -/
theorem RegBO_le_of_two_point (f : ℝ → ℝ → ℝ) (hf : IsAggFn f)
    (hfm : Measurable (Function.uncurry f)) (c : ℝ)
    (h₂ : ∀ y ∈ Set.Icc (0:ℝ) 1, ∀ α ∈ Set.Icc (0:ℝ) 1, ∀ a ∈ Set.Icc (0:ℝ) 1, ∀ b ∈ Set.Icc (0:ℝ) 1,
      α * a + (1 - α) * b = y → α * (f y a - a) ^ 2 + (1 - α) * (f y b - b) ^ 2 ≤ c)
    (h₁ : ∀ y ∈ Set.Icc (0:ℝ) 1, ∀ α ∈ Set.Icc (0:ℝ) 1, ∀ a ∈ Set.Icc (0:ℝ) 1, ∀ b ∈ Set.Icc (0:ℝ) 1,
      α * a + (1 - α) * b = y → α * (f a y - a) ^ 2 + (1 - α) * (f b y - b) ^ 2 ≤ c) :
    RegBO.{u} f ≤ (c : EReal) := by sorry

end PriorAgnosticAgg
