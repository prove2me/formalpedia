-- Prove2me | Theorems.hex_23.hex_9b.Thm_UniformKIV_zaitsev_lemma_4_1
-- name    : UniformKIV.zaitsev_lemma_4_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:08:00.305207+00:00
-- url     : https://prove2.me/theorems/239beb5d-079c-51f9-b50d-530f1e429be7
-- title:
--   Lemma 4.1 — uniform closeness of the smoothed density to the Gaussian density
-- statement:
--   Let $\nu$ be a probability law on $\mathbb R^k$ with mean $0$ and $\|y\|\le a$ $\nu$-a.s., where $a>0$. Let $\xi_1,\dots,\xi_n$ be i.i.d. with law $\nu$, put $S_n=n^{-1/2}(\xi_1+\dots+\xi_n)$ and $\tau=a/\sqrt n$, and let $W\sim N(0,I_k)$ be independent of $S_n$. Write $\bar S=S_n+\beta W$; its covariance matrix is $D=\mathrm{cov}(\nu)+\beta^2I_k$. Let $\sigma_0>0$ satisfy $\sigma_0^2\|u\|^2\le u^{\mathsf T}Du$ for all $u$.
--
--   There are absolute constants $c_1,c_2,c_7>0$ such that, if $k\ge1$,
--   $$\tau\le\frac{c_1}{k},\qquad\tau\le e^{-1},\qquad \beta^2\ge c_2\,k^3\tau^2|\ln\tau| ,$$
--   then the density $p$ of $\bar S=S_n+\beta W$ satisfies, for every $x\in\mathbb R^k$,
--   $$\big|p(x)-\varphi_D(x)\big|\le\frac{c_7\,\big(k^{3/2}\tau\sigma_0^{-1}+\tau\big)}{(2\pi)^{k/2}(\det D)^{1/2}},$$
--   where $\varphi_D$ is the density of $N(0,D)$.
--
--   This is a uniform local limit theorem for Gaussian-smoothed sums, with dimension-explicit error. Lemma 5.1 applies it to conjugate laws at their means to obtain relative (non-uniform) density estimates.
--
--   **Formalization Note** Vectors live in `EuclideanSpace ℝ (Fin k)`. $\mathrm{cov}$, $D(\nu,\beta)=\mathrm{cov}(\nu)+\beta^2I$, $\bar\nu(v)$, the mean vector and $\varphi_D$ are the platform definitions `covMat`, `smoothCov`, `tilt`, `meanVec`, `gaussDens`; `smoothDensity n ν β` is the density of $S_n+\beta W$. The positive number $\sigma_0$ may be any lower bound for the square root of the smallest eigenvalue of $D$.
-- source:
--   A. Yu. Zaitsev, Estimates of the Lévy–Prokhorov distance in the multivariate central limit theorem for random variables with finite exponential moments, Teor. Veroyatn. Primen. 31(2) (1986) 246–265, §4, Lemma 4.1, p. 254, eq. (4.2) (proof pp. 254–257), specialised to summands bounded by a (mean-zero laws on the ball of radius a lie in B_k(a) ⊆ A_k(c a), p. 248), with absolute constants; smoothing b²I and Gaussian part of F merged into β² (b² = d² = β²/2).

import Mathlib
import Definitions.hex_83.hex_10.Def_UniformKIV_conjugateLaw
import Definitions.hex_b8.hex_c6.Def_UniformKIV_smoothDensity

open MeasureTheory UniformKIV

theorem UniformKIV.zaitsev_lemma_4_1 :
    ∃ c1 c2 c7 : ℝ, 0 < c1 ∧ 0 < c2 ∧ 0 < c7 ∧
      ∀ (k : ℕ) (ν : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure ν] (a : ℝ),
      1 ≤ k → 0 < a → (∀ᵐ y ∂ν, ‖y‖ ≤ a) → ∫ y, y ∂ν = 0 →
      ∀ n : ℕ, 1 ≤ n → a / Real.sqrt n ≤ c1 / k → a / Real.sqrt n ≤ Real.exp (-1) →
      ∀ β σ0 : ℝ, 0 < σ0 →
      c2 * (k : ℝ) ^ 3 * (a / Real.sqrt n) ^ 2 * |Real.log (a / Real.sqrt n)| ≤ β ^ 2 →
      (∀ u : EuclideanSpace ℝ (Fin k), σ0 ^ 2 * ‖u‖ ^ 2 ≤ quadForm (smoothCov ν β) u u) →
      ∀ x : EuclideanSpace ℝ (Fin k),
        |smoothDensity n ν β x - gaussDens (smoothCov ν β) x| ≤
          c7 * ((k : ℝ) * Real.sqrt k * (a / Real.sqrt n) / σ0 + a / Real.sqrt n) /
            Real.sqrt ((2 * Real.pi) ^ k * (smoothCov ν β).det) := by sorry
