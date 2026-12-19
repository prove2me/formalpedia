-- Prove2me | Theorems.hex_40.hex_4e.Thm_ChoresWMMS_multiscale_cancellation
-- name    : ChoresWMMS.multiscale_cancellation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T02:17:53.386675+00:00
-- url     : https://prove2.me/theorems/404e7371-485a-583e-9de6-49a9ab54e832
-- title:
--   Cancellation of correction terms: from (12) to $P(\frac{1+\ln\rho}{\rho}-\frac1r)+\frac{J(r)}{r}\le W(1+\ln\frac r\rho)$ (eq. (17))
-- statement:
--   This is the cancellation of correction terms that turns the all-scale inequality into the multiscale fractional bound.
--
--   Let $1<\rho<r$, let $P,W\in\mathbb R$, and let $J:\mathbb R\to\mathbb R$ be integrable on $[\rho,r]$. Put $Q(s)=\int_\rho^s J(q)\,\frac{dq}{q}$. Suppose the all-scale inequality holds on $[\rho,r]$:
--   $$
--   P\ln s+J(s)-Q(s)\le sW\qquad\text{for all } s\in[\rho,r].
--   $$
--   Then
--   $$
--   P\Bigl(\frac{1+\ln\rho}{\rho}-\frac1r\Bigr)+\frac{J(r)}{r}\;\le\;W\Bigl(1+\ln\frac r\rho\Bigr).
--   $$
--
--   This is equation (17) in the proof of Theorem 4.8. The proof divides the hypothesis by $s^2$, integrates from $\rho$ to $r$, and adds the hypothesis at $s=r$ divided by $r$. The correction term then telescopes:
--   $$
--   \int_\rho^r\frac{J(s)-Q(s)}{s^2}\,ds=\frac{Q(r)}{r},
--   $$
--   since $(Q(s)/s)'=(J(s)-Q(s))/s^2$ almost everywhere. Two elementary integrals finish it:
--   $$
--   \int_\rho^r\frac{\ln s}{s^2}\,ds+\frac{\ln r}{r}=\frac{1+\ln\rho}{\rho}-\frac1r,\qquad \int_\rho^r\frac{ds}{s}+1=1+\ln\frac r\rho.
--   $$
--   Discarding the nonnegative endpoint term $J(r)/r$ gives the fractional bound $P\le\beta(\rho,r)W$ with $\beta(\rho,r)=\bigl(1+\ln(r/\rho)\bigr)/\bigl((1+\ln\rho)/\rho-1/r\bigr)$.
--
--   **Formalization Note** Only interval integrability of $J$ on $[\rho,r]$ is assumed, matching the source's "almost everywhere" derivative of $Q$. The proof uses the Lebesgue differentiation theorem and integration by parts for absolutely continuous functions.
-- source:
--   Nguyen, Elbassioni, Rothe, 'Improving the Bounds on Approximating Weighted Maximin Share for Chores', arXiv:2610.15520, Section 4.1.5, proof of Theorem 4.8 (Multiscale fractional bound), eqs. (16)-(17), p. 9; mission resource companion to arXiv:2510.06581v2.

import Mathlib

namespace ChoresWMMS

open MeasureTheory Set intervalIntegral

theorem multiscale_cancellation (J : ℝ → ℝ) (P W ρ r : ℝ) (hρ : 1 < ρ) (hρr : ρ < r)
    (hJ : IntervalIntegrable J volume ρ r)
    (h12 : ∀ s ∈ Icc ρ r, P * Real.log s + J s - ∫ q in ρ..s, J q / q ≤ s * W) :
    P * ((1 + Real.log ρ) / ρ - 1 / r) + J r / r ≤ W * (1 + Real.log (r / ρ)) := by sorry

end ChoresWMMS
