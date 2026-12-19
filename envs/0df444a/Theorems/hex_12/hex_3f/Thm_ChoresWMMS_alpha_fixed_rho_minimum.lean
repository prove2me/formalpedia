-- Prove2me | Theorems.hex_12.hex_3f.Thm_ChoresWMMS_alpha_fixed_rho_minimum
-- name    : ChoresWMMS.alpha_fixed_rho_minimum
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:28:24.76429+00:00
-- url     : https://prove2.me/theorems/123f3460-c7e4-5b77-b71d-b73eecdbd950
-- title:
--   For fixed $1<\rho<e$: unique critical $x_0$ and $\min_x\alpha(\rho,\rho x)=\rho(1+x_0)$
-- statement:
--   For a fixed eligibility threshold $\rho$, the optimal ratio $r/\rho$ is the unique root of $x(1+\ln\rho)=2+\ln x$.
--
--   Let $\alpha(\rho,r)=\rho+\dfrac{1+\ln(r/\rho)}{(1+\ln\rho)/\rho-1/r}$ for $1<\rho<r$. Fix $\rho$ with $1<\rho<e$. Then there is a unique $x_0>1$ with
--   $$
--   x_0\,(1+\ln\rho)=2+\ln x_0 .
--   $$
--   Moreover, along the ray $r=\rho x$, $x>1$, the function $\alpha(\rho,\cdot)$ is minimized at $x_0$, with value
--   $$
--   \alpha(\rho,\rho x_0)=\rho(1+x_0)\le\alpha(\rho,\rho x)\qquad\text{for all } x>1 .
--   $$
--
--   This is the first step in the source's computation of $\alpha^\star$ (proof of Lemma 4.1). The derivative of the fractional term changes sign only at $x_0$. At that point $\beta(\rho,\rho x_0)=\rho x_0$, which reduces the two-parameter minimization to one variable.
-- source:
--   Nguyen, Elbassioni, Rothe (arXiv:2610.15520), Appendix 7, Proof of Lemma 4.1, p. 17: 'For fixed 1 < ρ < e, the derivative of the fractional term in x has the sign of x(1 + ln ρ) − 2 − ln x. It vanishes at a unique x > 1. At that value, x(1 + ln ρ) = 2 + ln x, β(ρ, ρx) = ρx.'

import Mathlib

namespace ChoresWMMS

theorem alpha_fixed_rho_minimum (ρ : ℝ) (h1 : 1 < ρ) (h2 : ρ < Real.exp 1) :
    ∃ x0 : ℝ, 1 < x0 ∧ x0 * (1 + Real.log ρ) = 2 + Real.log x0 ∧
      (∀ y : ℝ, 1 < y → y * (1 + Real.log ρ) = 2 + Real.log y → y = x0) ∧
      ρ + (1 + Real.log (ρ * x0 / ρ)) / ((1 + Real.log ρ) / ρ - 1 / (ρ * x0)) = ρ * (1 + x0) ∧
      ∀ x : ℝ, 1 < x →
        ρ * (1 + x0) ≤ ρ + (1 + Real.log (ρ * x / ρ)) / ((1 + Real.log ρ) / ρ - 1 / (ρ * x)) := by sorry

end ChoresWMMS
