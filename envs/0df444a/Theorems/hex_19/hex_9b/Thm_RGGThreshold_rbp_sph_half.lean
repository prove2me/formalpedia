-- Prove2me | Theorems.hex_19.hex_9b.Thm_RGGThreshold_rbp_sph_half
-- name    : RGGThreshold.rbp_sph_half
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:27:20.099166+00:00
-- url     : https://prove2.me/theorems/199bf42b-4b59-5561-8c70-8e9e1e9242c3
-- title:
--   Half-line moments of a sphere marginal versus the Gaussian
-- statement:
--   There is an absolute constant $C>0$ such that the following holds. Let $m\ge3$, let $\sigma_m$ be the law of the first coordinate $y_1$ of a uniform point of $S^{m-1}\subset\mathbb R^m$, let $\theta\in\mathbb R$ and $T=\sqrt m\,\theta$. With $\phi,\Phi$ the standard Gaussian density and distribution function,
--
--   $$\Big|\sigma_m[\theta,\infty)-\Phi(-T)\Big|\le\frac Cm,\quad \Big|\mathbb E[y_1;y_1\ge\theta]-\frac{\phi(T)}{\sqrt m}\Big|\le\frac{C}{m^{3/2}},$$
--   $$\Big|\mathbb E[y_1^2;y_1\ge\theta]-\frac{\Phi(-T)+T\phi(T)}{m}\Big|\le\frac C{m^2},\quad \Big|\mathbb E[y_1^4;y_1\ge\theta]-\frac{3\Phi(-T)+(T^3+3T)\phi(T)}{m^2}\Big|\le\frac C{m^3},$$
--
--   and similarly on the half-line $y_1<\theta$:
--
--   $$\Big|\sigma_m(-\infty,\theta)-\Phi(T)\Big|\le\frac Cm,\quad \Big|\mathbb E[y_1;y_1<\theta]+\frac{\phi(T)}{\sqrt m}\Big|\le\frac{C}{m^{3/2}},$$
--   $$\Big|\mathbb E[y_1^2;y_1<\theta]-\frac{\Phi(T)-T\phi(T)}{m}\Big|\le\frac C{m^2},\quad \Big|\mathbb E[y_1^4;y_1<\theta]-\frac{3\Phi(T)-(T^3+3T)\phi(T)}{m^2}\Big|\le\frac C{m^3}.$$
--
--   The right-hand Gaussian quantities are exactly $m^{-k/2}\,\mathbb E[g^k;g\ge T]$ (resp. $g<T$) for $g\sim N(0,1)$, $k=0,1,2,4$. This is an absolute-error version of Lemma 4.6 of the source (comparison of the moments of a truncated sphere marginal with those of a truncated Gaussian), used in the proof of Proposition 6.1; it follows from the density comparison $|\psi_m(t)-\phi(t)|\le O((1+t^4)/m)\phi(t)$ of Lemma 4.4.
-- source:
--   Hunter–Milojević–Sudakov, Distinguishability Threshold for Random Geometric Graphs, arXiv:2607.22480 (STOC 2027 #822), Lemma 4.6 and proof of Proposition 6.1, pp.13–22

import Mathlib
import Definitions.hex_1e.hex_e6.Def_RGGThreshold_routeB

open MeasureTheory

namespace RGGThreshold

theorem rbp_sph_half : ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 3 ≤ m → ∀ θ T : ℝ, T = Real.sqrt m * θ →
    |(sphMarg m).real (Set.Ici θ) - gaussCDF (-T)| ≤ C / m ∧
    |(∫ x in Set.Ici θ, x ∂(sphMarg m)) - gaussPDF T / Real.sqrt m| ≤ C / (m * Real.sqrt m) ∧
    |(∫ x in Set.Ici θ, x ^ 2 ∂(sphMarg m)) - (gaussCDF (-T) + T * gaussPDF T) / m| ≤ C / m ^ 2 ∧
    |(∫ x in Set.Ici θ, x ^ 4 ∂(sphMarg m)) -
        (3 * gaussCDF (-T) + (T ^ 3 + 3 * T) * gaussPDF T) / m ^ 2| ≤ C / m ^ 3 ∧
    |(sphMarg m).real (Set.Iio θ) - gaussCDF T| ≤ C / m ∧
    |(∫ x in Set.Iio θ, x ∂(sphMarg m)) + gaussPDF T / Real.sqrt m| ≤ C / (m * Real.sqrt m) ∧
    |(∫ x in Set.Iio θ, x ^ 2 ∂(sphMarg m)) - (gaussCDF T - T * gaussPDF T) / m| ≤ C / m ^ 2 ∧
    |(∫ x in Set.Iio θ, x ^ 4 ∂(sphMarg m)) -
        (3 * gaussCDF T - (T ^ 3 + 3 * T) * gaussPDF T) / m ^ 2| ≤ C / m ^ 3 := by sorry

end RGGThreshold
