-- Prove2me | Theorems.hex_17.hex_f8.Thm_ChoresWMMS_optimal_parameters_twelve_digits
-- name    : ChoresWMMS.optimal_parameters_twelve_digits
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:16:38.085844+00:00
-- url     : https://prove2.me/theorems/17f8760e-e2ad-57ed-9c80-21c012c1a8d2
-- title:
--   $\rho^\star\approx1.1024340960285$, $r^\star\approx3.0218004311$ to twelve digits
-- statement:
--   The optimal parameters $\rho^\star$ and $r^\star$ to twelve decimal places (Appendix, Lemma 4.1).
--
--   Let $\alpha(\rho,r)=\rho+\dfrac{1+\ln(r/\rho)}{(1+\ln\rho)/\rho-1/r}$ on $\Omega=\{1<\rho<r\}$, and let $(\rho^\star,r^\star)\in\Omega$ be a global minimizer of $\alpha$ on $\Omega$. Then
--   $$
--   1.1024340960285<\rho^\star<1.1024340960286,\qquad 3.021800431099<r^\star<3.021800431101 .
--   $$
--
--   The Appendix of the source reports $\rho^\star\approx1.1024340960285306$ and $r^\star\approx3.0218004310998404$. These are the eligibility threshold and the upper scale of the multiscale argument at which the universal factor $\alpha^\star=\rho^\star+r^\star$ is achieved. The existing formalization [optimal_parameters_value](p2m:theorem/3619e32b-4b78-56a9-afd3-a6d77f576776) certifies ten digits; this statement sharpens both enclosures.
-- source:
--   Nguyen, Elbassioni, Rothe (arXiv:2610.15520), Appendix, proof of Lemma 4.1, p. 17: 'This gives the numerical parameter values ρ* ≈ 1.1024340960285306, r* ≈ 3.0218004310998404, α* ≈ 4.124234527128371.'

import Mathlib

namespace ChoresWMMS

theorem optimal_parameters_twelve_digits (ρs rs : ℝ) (h1 : 1 < ρs) (h2 : ρs < rs)
    (hmin : ∀ ρ r : ℝ, 1 < ρ → ρ < r →
      ρs + (1 + Real.log (rs / ρs)) / ((1 + Real.log ρs) / ρs - 1 / rs) ≤
        ρ + (1 + Real.log (r / ρ)) / ((1 + Real.log ρ) / ρ - 1 / r)) :
    (1.1024340960285 : ℝ) < ρs ∧ ρs < 1.1024340960286 ∧ (3.021800431099 : ℝ) < rs ∧ rs < 3.021800431101 := by sorry

end ChoresWMMS
