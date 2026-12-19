-- Prove2me | Theorems.hex_16.hex_89.Thm_UniformKIV_zaitsev_lemma_2_1
-- name    : UniformKIV.zaitsev_lemma_2_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:07:16.593675+00:00
-- url     : https://prove2.me/theorems/1689fad0-e596-56e0-9a8b-c0fabc8a8a42
-- title:
--   Lemma 2.1 — covariance, mean and cumulant function of a tilted bounded law
-- statement:
--   There is an absolute constant $c>0$ with the following property. Let $\nu$ be a probability law on $\mathbb R^k$ with mean $0$ and $\|y\|\le a$ $\nu$-a.s. ($a>0$), and write $C=\mathrm{cov}(\nu)$. Let $v\in\mathbb R^k$ with $\|v\|a\le 1/2$, and let $\bar\nu=\bar\nu(v)$ be the conjugate law $\bar\nu(dy)\propto e^{\langle v,y\rangle}\nu(dy)$, with mean $\bar m$ and covariance $\bar C$. Then for all $u,w\in\mathbb R^k$:
--
--   1. the covariance changes by a relative error $c\|v\|a$:
--   $$\big|u^{\mathsf T}\bar Cw-u^{\mathsf T}Cw\big|\le c\,\|v\|a\,(u^{\mathsf T}Cu)^{1/2}(w^{\mathsf T}Cw)^{1/2};$$
--   2. the mean is $Cv$ up to a second-order error:
--   $$\big|\langle \bar m,u\rangle-u^{\mathsf T}Cv\big|\le c\,\|v\|a\,(v^{\mathsf T}Cv)^{1/2}(u^{\mathsf T}Cu)^{1/2};$$
--   3. the cumulant generating function is quadratic up to a third-order error:
--   $$\Big|\ln\int e^{\langle v,y\rangle}\nu(dy)-\tfrac12 v^{\mathsf T}Cv\Big|\le c\,\|v\|a\;v^{\mathsf T}Cv .$$
--
--   These are Zaitsev's relations (2.5)–(2.8) for the class $A_k(\tau)$, specialised to bounded summands. With $v=h/\sqrt n$ they describe the conjugate laws $\bar F(h)$ of normalised sums $S_n$, where $\|v\|a=\|h\|\tau$ with $\tau=a/\sqrt n$, and they drive the saddle-point analysis of Lemmas 3.1–3.2, 5.1 and 6.1.
--
--   **Formalization Note** Vectors live in `EuclideanSpace ℝ (Fin k)`. $\mathrm{cov}$, $D(\nu,\beta)=\mathrm{cov}(\nu)+\beta^2I$, $\bar\nu(v)$, the mean vector and $\varphi_D$ are the platform definitions `covMat`, `smoothCov`, `tilt`, `meanVec`, `gaussDens`; `smoothDensity n ν β` is the density of $S_n+\beta W$. The positive number $\sigma_0$ may be any lower bound for the square root of the smallest eigenvalue of $D$.
-- source:
--   A. Yu. Zaitsev, Estimates of the Lévy–Prokhorov distance in the multivariate central limit theorem for random variables with finite exponential moments, Teor. Veroyatn. Primen. 31(2) (1986) 246–265, §2, Lemma 2.1, p. 251, eqs. (2.5)–(2.8), specialised to summands bounded by a (mean-zero laws on the ball of radius a lie in B_k(a) ⊆ A_k(c a), p. 248), with absolute constants.

import Mathlib
import Definitions.hex_83.hex_10.Def_UniformKIV_conjugateLaw

open MeasureTheory UniformKIV

theorem UniformKIV.zaitsev_lemma_2_1 :
    ∃ c : ℝ, 0 < c ∧
      ∀ (k : ℕ) (ν : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure ν] (a : ℝ),
      0 < a → (∀ᵐ y ∂ν, ‖y‖ ≤ a) → ∫ y, y ∂ν = 0 →
      ∀ v : EuclideanSpace ℝ (Fin k), ‖v‖ * a ≤ 1 / 2 →
        (∀ u w : EuclideanSpace ℝ (Fin k),
          |quadForm (covMat (tilt ν v)) u w - quadForm (covMat ν) u w| ≤
            c * (‖v‖ * a) * Real.sqrt (quadForm (covMat ν) u u) *
              Real.sqrt (quadForm (covMat ν) w w)) ∧
        (∀ u : EuclideanSpace ℝ (Fin k),
          |inner ℝ (meanVec (tilt ν v)) u - quadForm (covMat ν) u v| ≤
            c * (‖v‖ * a) * Real.sqrt (quadForm (covMat ν) v v) *
              Real.sqrt (quadForm (covMat ν) u u)) ∧
        |Real.log (∫ y, Real.exp (inner ℝ v y) ∂ν) - quadForm (covMat ν) v v / 2| ≤
          c * (‖v‖ * a) * quadForm (covMat ν) v v := by sorry
