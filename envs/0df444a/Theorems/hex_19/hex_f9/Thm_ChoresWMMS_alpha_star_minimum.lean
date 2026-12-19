-- Prove2me | Theorems.hex_19.hex_f9.Thm_ChoresWMMS_alpha_star_minimum
-- name    : ChoresWMMS.alpha_star_minimum
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:37:10.598932+00:00
-- url     : https://prove2.me/theorems/19f9e82f-185f-5e30-bfd2-192bb5dedce7
-- title:
--   Lemma 4.1: $\alpha^\star=\min\alpha(\rho,r)$ is attained, with value given by eq. (32)
-- statement:
--   Lemma 4.1 (exact form): $\alpha^\star$ is attained, and its value is given by the root of eq. (32).
--
--   For $1<\rho<r$ let
--   $$
--   \alpha(\rho,r)=\rho+\frac{1+\ln(r/\rho)}{\dfrac{1+\ln\rho}{\rho}-\dfrac1r}.
--   $$
--   There is a point $(\rho^*,r^*)$ with $1<\rho^*<r^*$ such that
--
--   1. $\alpha(\rho^*,r^*)\le\alpha(\rho,r)$ for every $1<\rho<r$, so $\alpha^\star=\min_{1<\rho<r}\alpha(\rho,r)$ exists and equals $\alpha(\rho^*,r^*)$;
--   2. with $x^*=r^*/\rho^*$,
--   $$
--   \alpha^\star=(1+x^*)\exp\Bigl(\frac{2+\ln x^*}{x^*}-1\Bigr);
--   $$
--   3. $x^*$ satisfies eq. (32): $(x^*)^2=(1+x^*)(1+\ln x^*)$.
--
--   This is the content of Lemma 4.1 behind its decimal value: the minimum defining $\alpha^\star$ exists and is characterized by (32). Numerically $\rho^*\approx1.1024341$, $r^*\approx3.0218004$ and $\alpha^\star\approx4.1242345$; the decimal bracket is a separate platform theorem.
-- source:
--   Nguyen, Elbassioni, Rothe (arXiv:2610.15520), Section 4, p. 4 (α⋆ = min over Ω of α(ρ, r), eq. (3); Lemma 4.1) and Appendix 7, Proof of Lemma 4.1, p. 17 (eqs. (31), (32)).

import Mathlib

namespace ChoresWMMS

theorem alpha_star_minimum :
    ∃ ρs rs : ℝ, 1 < ρs ∧ ρs < rs ∧
      (∀ ρ r : ℝ, 1 < ρ → ρ < r →
        ρs + (1 + Real.log (rs / ρs)) / ((1 + Real.log ρs) / ρs - 1 / rs) ≤
          ρ + (1 + Real.log (r / ρ)) / ((1 + Real.log ρ) / ρ - 1 / r)) ∧
      ρs + (1 + Real.log (rs / ρs)) / ((1 + Real.log ρs) / ρs - 1 / rs) =
        (1 + rs / ρs) * Real.exp ((2 + Real.log (rs / ρs)) / (rs / ρs) - 1) ∧
      (rs / ρs) ^ 2 = (1 + rs / ρs) * (1 + Real.log (rs / ρs)) := by sorry

end ChoresWMMS
