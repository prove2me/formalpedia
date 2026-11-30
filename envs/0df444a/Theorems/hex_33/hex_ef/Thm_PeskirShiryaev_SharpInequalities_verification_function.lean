-- Prove2me | Theorems.hex_33.hex_ef.Thm_PeskirShiryaev_SharpInequalities_verification_function
-- name    : PeskirShiryaev.SharpInequalities.verification_function
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:11:16.680119+00:00
-- url     : https://prove2.me/theorems/33ef5ed4-1290-4cea-9f88-ecb971011a89
-- title:
--   Verification function for the logarithmic maximal inequalities
-- statement:
--   Fix $c>1$ and one of the two costs $G(y)=y\log y$ or $G(y)=y\log^+ y$, and let $W_G(x;c)$ be the explicit constant of Corollary 19.2 (for $y\log y$) or Corollary 19.4 (for $y\log^+y$). There exist a function $L(y,s)$, a slope function $h(s)$ and a constant $A$ such that
--
--   1. $h$ is measurable, $h(s)\le 0$ for every $s$, and $-h(s)\le A\,(1+\log^+ s)$ for $s\ge0$;
--   2. $L$ is affine in $y$ with slope $h(s)$: $$L(y',s)=L(y,s)+h(s)\,(y'-y)\qquad\text{for all }y,y',s;$$
--   3. (majorant) $s-c\,G(y)\le L(y,s)$ whenever $0\le y\le s$;
--   4. (new maxima) $L(y,y)\le L(y,s)$ whenever $0\le s\le y$;
--   5. (initial value) $L(x,x)=W_G(x;c)$ for every $x\ge0$.
--
--   For $y\log y$ one may take, with $\alpha=(c-1)/c$, $v_*=c/(e(c-1))$ and $\bar s=\max(s,v_*)$, $$L(y,s)=c\bar s-cy-cy\log(\alpha\bar s),$$ which is the value function (19.2.25) on its continuation region extended linearly in $y$. For $y\log^+y$ one uses $u_*$ below $u_*$ (constant), $s+(1-y)\big(c+\log((s-1)(c-1))\big)$ for $u_*\le s\le s_*$ (the function (19.2.38)), and the previous formula for $s\ge s_*$.
--
--   These five properties make $L(X_n,S_n)$ a pathwise supermartingale-type majorant of $S_n-cG(X_n)$ along any nonnegative sequence, which yields the maximal inequalities of Corollary 19.6 for all nonnegative submartingales.
-- source:
--   Peskir and Shiryaev, Optimal Stopping and Free-Boundary Problems (Birkhäuser 2006), https://doi.org/10.1007/978-3-7643-7390-0, Section 19.2, printed pp. 274-282, eqs. (19.2.25), (19.2.28), (19.2.38)-(19.2.40), (19.2.45)

import Definitions.hex_1f.hex_4c.Def_PeskirShiryaev_SharpInequalities_submartingaleSetting
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace PeskirShiryaev.SharpInequalities

theorem verification_function (k : LogCost) (c : ℝ) (hc : 1 < c) :
    ∃ (L : ℝ → ℝ → ℝ) (h : ℝ → ℝ) (A : ℝ),
      Measurable h ∧ (∀ s, h s ≤ 0) ∧
      (∀ s, 0 ≤ s → -h s ≤ A * (1 + max (Real.log s) 0)) ∧
      (∀ y y' s, L y' s = L y s + h s * (y' - y)) ∧
      (∀ y s, 0 ≤ y → y ≤ s → s - c * logarithmicCost k y ≤ L y s) ∧
      (∀ s y, 0 ≤ s → s ≤ y → L y y ≤ L y s) ∧
      (∀ x, 0 ≤ x → L x x = boundConstant k x c) := by sorry

end PeskirShiryaev.SharpInequalities
