-- Prove2me | Theorems.hex_39.hex_3b.Thm_ChoresWMMS_optimal_loss_split
-- name    : ChoresWMMS.optimal_loss_split
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:34:16.167519+00:00
-- url     : https://prove2.me/theorems/393b255e-9a68-5c88-b96d-2c78a2eedf23
-- title:
--   $\beta(\rho^\star,r^\star)=r^\star\approx3.0218$ and $\rho^\star\approx1.1024$
-- statement:
--   At the optimal parameters, the fractional loss equals $r^\star$ (Section 6 and Appendix, Lemma 4.1).
--
--   Let
--   $$
--   \beta(\rho,r)=\frac{1+\ln(r/\rho)}{\dfrac{1+\ln\rho}{\rho}-\dfrac1r},\qquad \alpha(\rho,r)=\rho+\beta(\rho,r),
--   $$
--   and let $(\rho^\star,r^\star)$ with $1<\rho^\star<r^\star$ be a minimizer of $\alpha$ over $\Omega=\{1<\rho<r\}$. Then
--
--   1. $\beta(\rho^\star,r^\star)=r^\star$, so $\alpha^\star=\rho^\star+r^\star$;
--   2. $3.0218004310<\beta(\rho^\star,r^\star)<3.0218004312$;
--   3. $1.1024340960<\rho^\star<1.1024340961$.
--
--   The conclusion of the paper splits the guarantee $\alpha(\rho,r)=\rho+\beta(\rho,r)$ into two separate losses: the fractional bound $\beta(\rho,r)\approx3.0218$ from the multiscale dual-price inequalities, and the additive rounding loss $\rho\approx1.1024$, which charges one eligible chore per agent. The first item is the critical-point identity $\beta(\rho,\rho x)=\rho x$ of the Appendix, applied at the optimum.
-- source:
--   Nguyen, Elbassioni, Rothe (arXiv:2610.15520), Section 6 (Conclusion), pp. 14-15: 'the guarantee α(ρ, r) = ρ + β(ρ, r) consists of two separate losses: the fractional bound β(ρ, r) ≈ 3.0218 obtained from the multiscale dual-price inequalities, and an additive loss of ρ ≈ 1.1024 incurred by rounding'; Appendix, proof of Lemma 4.1, p. 17: 'At that value, x(1 + ln ρ) = 2 + ln x, β(ρ, ρx) = ρx.'

import Mathlib

namespace ChoresWMMS

theorem optimal_loss_split (ρs rs : ℝ) (h1 : 1 < ρs) (h2 : ρs < rs)
    (hmin : ∀ ρ r : ℝ, 1 < ρ → ρ < r →
      ρs + (1 + Real.log (rs / ρs)) / ((1 + Real.log ρs) / ρs - 1 / rs) ≤
        ρ + (1 + Real.log (r / ρ)) / ((1 + Real.log ρ) / ρ - 1 / r)) :
    (1 + Real.log (rs / ρs)) / ((1 + Real.log ρs) / ρs - 1 / rs) = rs ∧
    (3.0218004310 : ℝ) < (1 + Real.log (rs / ρs)) / ((1 + Real.log ρs) / ρs - 1 / rs) ∧
    (1 + Real.log (rs / ρs)) / ((1 + Real.log ρs) / ρs - 1 / rs) < 3.0218004312 ∧
    (1.1024340960 : ℝ) < ρs ∧ ρs < 1.1024340961 := by sorry

end ChoresWMMS
