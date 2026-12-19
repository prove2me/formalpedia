-- Prove2me | Theorems.hex_14.hex_d3.Thm_UniformKIV_zaitsev_lemma_7_1
-- name    : UniformKIV.zaitsev_lemma_7_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:49:18.114649+00:00
-- url     : https://prove2.me/theorems/14d3da11-902e-5134-87d4-48aa480fff65
-- title:
--   Zaitsev's Lemma 7.1: smoothed Gaussian approximation on the box P
-- statement:
--   There are absolute constants $c_1,c_2,c_3,c_4>0$ with the following property. Let $k\ge1$, let $\rho$ be a probability law on $\mathbb R^k$ with mean zero and $\|\xi\|\le a$ almost surely for $\xi\sim\rho$, where $a>0$. Assume its covariance matrix $\Sigma=E\{\xi\xi^\top\}$ is diagonal with non-increasing diagonal entries,
--
--   $$\Sigma_{11}\ge\Sigma_{22}\ge\dots\ge\Sigma_{kk}.$$
--
--   Let $\nu=N(0,\Sigma)$, let $n\ge1$, and put $\tau=a/\sqrt n$. Let $S_n=n^{-1/2}\sum_{i=1}^n\xi_i$ with $\xi_1,\dots,\xi_n$ i.i.d. $\sim\rho$, let $\eta\sim\nu$, and let $W\sim N(0,I_k)$ be independent of $S_n$ and of $\eta$. Assume
--
--   $$\tau\le c_1/k,\qquad \tau\le e^{-1},\qquad \beta^2\ge c_2\,k^3\tau^2|\ln\tau| .$$
--
--   Put $\sigma_j^2=\Sigma_{jj}+\beta^2$, the variances of the coordinates of $S_n+\beta W$, and let
--
--   $$P=\{x\in\mathbb R^k:\ |x_j|\le 2\sigma_j|\ln\tau|^{1/2}\ \text{for } j=1,\dots,k\}.$$
--
--   Then for every closed set $X\subseteq P$,
--
--   $$P(S_n+\beta W\in X)\le P\big(\eta+\beta W\in X^{(\varepsilon)}\big)+c_4\,k\,\tau,\qquad \varepsilon=c_3\,k^{3/2}\tau|\ln\tau| ,$$
--
--   where $X^{(\varepsilon)}=\{y:\ \exists u\in X,\ \max_j|y_j-u_j|\le\varepsilon\}$ is the closed $\varepsilon$-neighbourhood of $X$ in the maximum norm.
--
--   This is Zaitsev's Lemma 7.1, $\bar F\{X\}\le\tilde\Phi\{X^{(\varepsilon)}\}+c_{25}k\tau$ for closed $X\subseteq P$, where $P=\{x: |D^{-1/2}x|\le 2|\ln\tau|^{1/2}\}$ and $D$ is the (diagonal) covariance matrix of the smoothed law. It is proved by induction on the dimension $k$, using conditional densities and the one-dimensional Lemma 6.2. Together with the Gaussian-type tail bounds (7.4) for the coordinates outside $P$, it gives Lemma 7.2 for arbitrary closed sets.
--
--   **Formalization Note.** The law of $S_n+\beta W$ is the image of $\rho^{\otimes n}\otimes N(0,I_k)$, with `stdGaussian` as the standard Gaussian on Euclidean space. The two smoothings $G_0=N(0,d^2I)$ and $G=N(0,b^2I)$ of the source are merged into $\beta^2 I$. $\nu$ is any law satisfying `IsGaussianWithCov` with the covariance $\int x\otimes x\,d\rho$. The box $P$ is read coordinatewise, as in the source's induction. The closed maximum-norm neighbourhood contains Zaitsev's open one.
-- source:
--   A. Yu. Zaitsev, Estimates of the Lévy–Prokhorov distance in the multivariate central limit theorem for random variables with finite exponential moments, Teor. Veroyatn. Primen. 31(2) (1986) 246–265, Lemma 7.1, inequality (7.1), p. 263 (box P defined at the start of §7, p. 263), under the standing conventions of §3 (p. 252) and (6.1) (p. 258), applied as in the proof of Theorem 1.1 (p. 264) to F G_0 with G_0 = N(0, d^2 I), d^2 = 8 b^2; notation X^(ε) from §1 (p. 246).

import Mathlib
import Definitions.hex_8e.hex_a1.Def_UniformKIV_Spectral
import Definitions.hex_39.hex_8e.Def_UniformKIV_Gaussian

open scoped InnerProductSpace
open MeasureTheory ProbabilityTheory UniformKIV

theorem UniformKIV.zaitsev_lemma_7_1 :
    ∃ c1 c2 c3 c4 : ℝ, 0 < c1 ∧ 0 < c2 ∧ 0 < c3 ∧ 0 < c4 ∧
      ∀ (k : ℕ) (ρ : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure ρ] (a : ℝ),
      0 < a → (∀ᵐ x ∂ρ, ‖x‖ ≤ a) → ∫ x, x ∂ρ = 0 →
      (∀ i j : Fin k, i ≠ j → ∫ x, x i * x j ∂ρ = 0) →
      (∀ i j : Fin k, i ≤ j → ∫ x, x j ^ 2 ∂ρ ≤ ∫ x, x i ^ 2 ∂ρ) →
      ∀ ν : Measure (EuclideanSpace ℝ (Fin k)), IsGaussianWithCov ν (∫ x, outer x x ∂ρ) →
      ∀ n : ℕ, 1 ≤ n → a / Real.sqrt n ≤ c1 / k → a / Real.sqrt n ≤ Real.exp (-1) →
      ∀ β : ℝ, c2 * (k : ℝ) ^ 3 * (a / Real.sqrt n) ^ 2 * |Real.log (a / Real.sqrt n)| ≤ β ^ 2 →
      ∀ X : Set (EuclideanSpace ℝ (Fin k)), IsClosed X →
        (∀ x ∈ X, ∀ j, |x j| ≤ 2 * Real.sqrt (∫ y, y j ^ 2 ∂ρ + β ^ 2) *
          Real.sqrt |Real.log (a / Real.sqrt n)|) →
        ((((Measure.pi fun _ : Fin n => ρ).prod (stdGaussian (EuclideanSpace ℝ (Fin k)))).map
            (fun p => (Real.sqrt n)⁻¹ • ∑ i, p.1 i + β • p.2)) X).toReal ≤
          (((ν.prod (stdGaussian (EuclideanSpace ℝ (Fin k)))).map (fun p => p.1 + β • p.2))
            {y | ∃ u ∈ X, ∀ j, |y j - u j| ≤
              c3 * (k : ℝ) * Real.sqrt k * (a / Real.sqrt n) * |Real.log (a / Real.sqrt n)|}).toReal +
            c4 * (k : ℝ) * (a / Real.sqrt n) := by sorry
