-- Prove2me | Theorems.hex_2a.hex_74.Thm_PriorAgnosticAgg_fPre_two_point_le
-- name    : PriorAgnosticAgg.fPre_two_point_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:51:54.436356+00:00
-- url     : https://prove2.me/theorems/2a747faa-c9ed-598f-b0d8-0bbb7648ce67
-- title:
--   $L(M_{x,y,z},f_{\mathrm{pre}})\le(5\sqrt5-11)/8$
-- statement:
--   Let $f_{\mathrm{pre}}$ be the precision-weighted average scheme. For every forecast $y\in[0,1]$, all $a,b\in[0,1]$ and every weight $\alpha\in[0,1]$ with $\alpha a+(1-\alpha)b=y$,
--   $$\alpha\,\bigl(f_{\mathrm{pre}}(y,a)-a\bigr)^2+(1-\alpha)\,\bigl(f_{\mathrm{pre}}(y,b)-b\bigr)^2\;\le\;\frac{5\sqrt5-11}{8}.$$
--   Equivalently, in the notation of Arieli et al., $L(M_{x,y,z},f_{\mathrm{pre}})\le(5\sqrt5-11)/8$ for all $0\le x\le y\le z\le1$. Here $M_{x,y,z}$ is the two-step martingale that starts at $y$, has the less-informed expert reporting $y$, and has the better-informed expert reporting $x$ or $z$ with the probabilities that keep the mean equal to $y$.
--
--   This pointwise inequality is the analytic heart of the upper bound for the precision scheme in the Blackwell-ordered setting (Theorem 1 of Arieli et al. 2018, which Corollary 4.1 of arXiv:2604.24517v2 reuses). Equality holds at $(x,y,z)=\bigl(\tfrac{3-\sqrt5}{4},\tfrac{1+\sqrt5}{4},1\bigr)$ and at its mirror image, so the bound is tight.
-- source:
--   Arieli, Babichenko, Smorodinsky 2018, Robust Forecast Aggregation, arXiv:1710.02838, proof of Theorem 1 (maximization of L(M_{x,y,z}, f_pre) over 0<=x<=y<=z<=1, regions K1-K4); used in Chen, Peng, Tang, arXiv:2604.24517v2, Corollary 4.1, pp. 17-18

import Mathlib
import Definitions.hex_21.hex_e8.Def_PriorAgnosticAgg_fPre

namespace PriorAgnosticAgg

/-- The two-step martingale extreme-point bound for the precision scheme (Arieli, Babichenko and
Smorodinsky 2018, proof of Theorem 1, the maximization of `L(M_{x,y,z}, f_pre)` over
`0 ≤ x ≤ y ≤ z ≤ 1`; used in arXiv:2604.24517v2, Corollary 4.1, p. 18): for every forecast `y ∈ [0,1]`
split into `a, b ∈ [0,1]` with weights `α, 1 − α` and mean `y`,
`α (f_pre(y, a) − a)² + (1 − α) (f_pre(y, b) − b)² ≤ (5√5 − 11)/8`. -/
theorem fPre_two_point_le :
    ∀ y ∈ Set.Icc (0:ℝ) 1, ∀ α ∈ Set.Icc (0:ℝ) 1, ∀ a ∈ Set.Icc (0:ℝ) 1, ∀ b ∈ Set.Icc (0:ℝ) 1,
      α * a + (1 - α) * b = y →
        α * (fPre y a - a) ^ 2 + (1 - α) * (fPre y b - b) ^ 2 ≤ (5 * Real.sqrt 5 - 11) / 8 := by sorry

end PriorAgnosticAgg
