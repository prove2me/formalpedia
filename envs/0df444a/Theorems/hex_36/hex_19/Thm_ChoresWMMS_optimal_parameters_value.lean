-- Prove2me | Theorems.hex_36.hex_19.Thm_ChoresWMMS_optimal_parameters_value
-- name    : ChoresWMMS.optimal_parameters_value
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:28:11.698086+00:00
-- url     : https://prove2.me/theorems/3619e32b-4b78-56a9-afd3-a6d77f576776
-- title:
--   Optimal parameters $\rho^\star\approx1.1024340960$, $r^\star\approx3.0218004311$
-- statement:
--   Numerical values of the optimal parameters $(\rho^\star,r^\star)$ of the universal upper bound.
--
--   For $1<\rho<r$ let
--   $$
--   \alpha(\rho,r)=\rho+\frac{1+\ln(r/\rho)}{(1+\ln\rho)/\rho-1/r}
--   $$
--   (eq. (3)). If $(\rho^\star,r^\star)$ with $1<\rho^\star<r^\star$ minimizes $\alpha$ over $\{1<\rho<r\}$, then
--   $$
--   1.1024340960<\rho^\star<1.1024340961,\qquad 3.0218004310<r^\star<3.0218004312 .
--   $$
--
--   This certifies the parameter values $\rho^\star\approx1.1024340960285306$ and $r^\star\approx3.0218004310998404$ reported after the proof of Lemma 4.1. They are the eligibility threshold and the scale range at which the guarantee $\alpha(\rho,r)=\rho+\beta(\rho,r)$ attains its optimum $\alpha^\star\approx4.1242345$: a rounding loss $\rho^\star\approx1.1024$ plus a fractional loss $\beta(\rho^\star,r^\star)=r^\star\approx3.0218$ (Section 6).
--
--   **Formalization Note** The minimizer is stated as a hypothesis; its existence and uniqueness are separate platform results (`ChoresWMMS.alpha_star_minimum`, `ChoresWMMS.alpha_star_unique_minimizer`).
-- source:
--   Nguyen, Elbassioni, Rothe (arXiv:2610.15520), Appendix (Section 7), proof of Lemma 4.1, p. 17: 'This gives the numerical parameter values ρ∗ ≈ 1.1024340960285306, r∗ ≈ 3.0218004310998404, α∗ ≈ 4.124234527128371.'; Section 6, p. 14-15: 'β(ρ, r) ≈ 3.0218 ... ρ ≈ 1.1024'

import Mathlib

namespace ChoresWMMS

theorem optimal_parameters_value (ρs rs : ℝ) (h1 : 1 < ρs) (h2 : ρs < rs)
    (hmin : ∀ ρ r : ℝ, 1 < ρ → ρ < r →
      ρs + (1 + Real.log (rs / ρs)) / ((1 + Real.log ρs) / ρs - 1 / rs) ≤
        ρ + (1 + Real.log (r / ρ)) / ((1 + Real.log ρ) / ρ - 1 / r)) :
    (1.1024340960 : ℝ) < ρs ∧ ρs < 1.1024340961 ∧ (3.0218004310 : ℝ) < rs ∧ rs < 3.0218004312 := by sorry

end ChoresWMMS
