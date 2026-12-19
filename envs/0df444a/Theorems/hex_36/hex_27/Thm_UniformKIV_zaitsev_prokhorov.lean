-- Prove2me | Theorems.hex_36.hex_27.Thm_UniformKIV_zaitsev_prokhorov
-- name    : UniformKIV.zaitsev_prokhorov
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:53:21.22066+00:00
-- url     : https://prove2.me/theorems/3627bbc0-0136-5537-a90d-24a8fbb829a3
-- title:
--   Zaitsev's Lévy–Prokhorov bound for normalised bounded sums
-- statement:
--   There are absolute constants $C,c>0$ with the following property. Let $m\ge0$, let $\rho$ be a probability law on $\mathbb R^m$ with mean zero and $\|\xi\|\le a$ almost surely for $\xi\sim\rho$, and let $\Sigma=E\{\xi\xi^\top\}$ be its covariance. Let $\nu=N(0,\Sigma)$, let $n\ge1$, and let $F_n$ be the law of the normalised sum
--
--   $$S_n=\frac1{\sqrt n}\sum_{i=1}^n\xi_i,\qquad \xi_1,\dots,\xi_n\ \text{i.i.d.}\sim\rho .$$
--
--   Then for every $\delta>0$ and every closed set $A\subseteq\mathbb R^m$,
--
--   $$F_n(A)\le\nu(A^{\delta})+C\,m^2\exp\Big(-\frac{c\,\delta\sqrt n}{m^2a}\Big),$$
--
--   where $A^{\delta}=\{x:\operatorname{dist}(x,A)\le\delta\}$ is the closed $\delta$-neighbourhood of $A$.
--
--   This is one half of Zaitsev's estimate $\pi(F,\Phi_F;\lambda)\le c\,d^2\exp\{-\lambda/(c\,d^2\tau)\}$ of the Lévy–Prokhorov-type distance between a law $F$ of the class $A_d(\tau)$ and the Gaussian law $\Phi_F$ with the same mean and covariance. The normalised sum of bounded mean-zero vectors lies in $A_m(c\,a/\sqrt n)$. Combined with the Strassen–Dudley theorem, it gives the coupling form of Zaitsev's theorem used in Lemma B.2 of Singh and Vijaykumar.
--
--   **Formalization Note.** The Gaussian law $\nu$ is any law satisfying `IsGaussianWithCov` with the covariance $\int x\otimes x\,d\rho$. Closed neighbourhoods are used; they contain the open neighbourhoods of Zaitsev's definition, so the statement is implied by his.
-- source:
--   A. Yu. Zaitsev, Estimates of the Levy-Prokhorov distance in the multivariate central limit theorem for random variables with finite exponential moments, Theory Probab. Appl. 31(2) (1986) 203-220, Theorem 1.1; as restated in A. Yu. Zaitsev, Estimates of transport distance in the central limit theorem, arXiv:2511.02033, eq. (17), together with the remark of its Section 2 that bounded mean-zero laws and their normalised sums belong to A_d(c tau). Used in Singh and Vijaykumar, arXiv:2302.06578v1, Lemma B.2 (p. 25).

import Mathlib
import Definitions.hex_8e.hex_a1.Def_UniformKIV_Spectral
import Definitions.hex_39.hex_8e.Def_UniformKIV_Gaussian

open scoped InnerProductSpace
open MeasureTheory ProbabilityTheory UniformKIV

theorem UniformKIV.zaitsev_prokhorov :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (m : ℕ) (ρ : Measure (EuclideanSpace ℝ (Fin m)))
      [IsProbabilityMeasure ρ] (a : ℝ), (∀ᵐ x ∂ρ, ‖x‖ ≤ a) → ∫ x, x ∂ρ = 0 →
      ∀ ν : Measure (EuclideanSpace ℝ (Fin m)), IsGaussianWithCov ν (∫ x, outer x x ∂ρ) →
      ∀ n : ℕ, 1 ≤ n → ∀ δ : ℝ, 0 < δ → ∀ F : Set (EuclideanSpace ℝ (Fin m)), IsClosed F →
        (((Measure.pi (fun _ : Fin n => ρ)).map
            (fun x : Fin n → EuclideanSpace ℝ (Fin m) => (Real.sqrt n)⁻¹ • ∑ i, x i)) F).toReal ≤
          (ν (Metric.cthickening δ F)).toReal +
            C * (m : ℝ) ^ 2 * Real.exp (-(c * δ * Real.sqrt n / ((m : ℝ) ^ 2 * a))) := by sorry
