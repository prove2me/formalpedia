-- Prove2me | Theorems.hex_1f.hex_bf.Thm_UniformKIV_zaitsev_lemma_6_2
-- name    : UniformKIV.zaitsev_lemma_6_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T09:03:56.810004+00:00
-- url     : https://prove2.me/theorems/1fbff21d-778c-5401-8860-d72ac813a675
-- title:
--   Zaitsev's Lemma 6.2: conditional Gaussian comparison of the last coordinate (integrated form)
-- statement:
--   There are absolute constants $c_1,c_2,c_3,c_4>0$ with the following property. Let $k=m+1\ge1$, let $\rho$ be a probability law on $\mathbb R^{k}$ with mean zero and $\|\xi\|\le a$ almost surely for $\xi\sim\rho$, where $a>0$. Assume its covariance matrix $\Sigma=E\{\xi\xi^\top\}$ is diagonal with non-increasing diagonal entries $\Sigma_{11}\ge\dots\ge\Sigma_{kk}$. Let $n\ge1$, put $\tau=a/\sqrt n$, let $S_n=n^{-1/2}\sum_{i=1}^n\xi_i$ with $\xi_i$ i.i.d. $\sim\rho$, and let $W\sim N(0,I_k)$ be independent of $S_n$. Assume
--
--   $$\tau\le c_1/k,\qquad \tau\le e^{-1},\qquad \beta^2\ge c_2\,k^3\tau^2|\ln\tau| .$$
--
--   Let $\bar F$ be the law of $V=S_n+\beta W$, put $\sigma_j^2=\Sigma_{jj}+\beta^2$ and $\sigma=\sigma_k$, and let $w=N(0,\sigma^2)$ be the centred Gaussian law with the variance of the last coordinate $V_k$. For $x=(x',x_k)\in\mathbb R^{k-1}\times\mathbb R$ and a set $X\subseteq\mathbb R^k$ write $X_{x'}=\{s\in\mathbb R:(x',s)\in X\}$ for the section and $X_{x'}^{\varepsilon}=\{t: \exists s\in X_{x'},\ |t-s|\le\varepsilon\}$. Let
--
--   $$P=\{x\in\mathbb R^k:\ |x_j|\le 2\sigma_j|\ln\tau|^{1/2},\ j=1,\dots,k\},\qquad \varepsilon=c_3\,k^{3/2}\tau|\ln\tau| .$$
--
--   Then for every closed set $X\subseteq P$,
--
--   $$\bar F\{X\}\le\int_{\mathbb R^k} w\{X_{x'}^{\varepsilon}\}\,\bar F(dx)+c_4\,\tau .$$
--
--   This is Zaitsev's Lemma 6.2, $U_{k,x'}\{A\}\le W\{A^{\varepsilon}\}+c_{25}\tau$ for the conditional law $U_{k,x'}$ of $V_k$ given $V'=x'$, every $x'$ with $|(D')^{-1/2}x'|\le2|\ln\tau|^{1/2}$ and every closed $A\subseteq[-2\sigma|\ln\tau|^{1/2},2\sigma|\ln\tau|^{1/2}]$, integrated against the law of $V'$: since $X\subseteq P$, every section $X_{x'}$ is such a set (or empty), and $\bar F\{X\}=\int U_{k,x'}\{X_{x'}\}\,p'(x')\,dx'$. This is the first inequality in the proof of Lemma 7.1, from which Lemma 7.1 follows by induction on the dimension.
--
--   **Formalization Note.** The law of $S_n+\beta W$ is the image of $\rho^{\otimes n}\otimes N(0,I_k)$, with `stdGaussian` as the standard Gaussian on Euclidean space; the two smoothings $G_0$, $G$ of the source are merged into $\beta^2 I$. The point $(x',s)$ is written as $x$ with its last coordinate replaced by $s$ (`Function.update`), so the integrand depends on $x$ only through $x'$. The neighbourhood $X_{x'}^{\varepsilon}$ is closed, so it contains Zaitsev's open one.
-- source:
--   A. Yu. Zaitsev, Estimates of the Lévy–Prokhorov distance in the multivariate central limit theorem for random variables with finite exponential moments, Teor. Veroyatn. Primen. 31(2) (1986) 246–265, Lemma 6.2, p. 260 (conditional law U_k = U_{k,x'} of the k-th coordinate given S' = x', p. 258–259; W = N(0, σ²), σ² = σ_k², p. 259), integrated against the law of S' exactly as in the first display of the proof of Lemma 7.1, p. 264; under the standing conventions of §3 (p. 252) and (6.1) (p. 258), applied as in the proof of Theorem 1.1 (p. 264) to F G_0 with G_0 = N(0, d^2 I), d^2 = 8 b^2.

import Mathlib
import Definitions.hex_8e.hex_a1.Def_UniformKIV_Spectral
import Definitions.hex_39.hex_8e.Def_UniformKIV_Gaussian

open scoped InnerProductSpace
open MeasureTheory ProbabilityTheory UniformKIV

theorem UniformKIV.zaitsev_lemma_6_2 :
    ∃ c1 c2 c3 c4 : ℝ, 0 < c1 ∧ 0 < c2 ∧ 0 < c3 ∧ 0 < c4 ∧
      ∀ (m : ℕ) (ρ : Measure (EuclideanSpace ℝ (Fin (m + 1)))) [IsProbabilityMeasure ρ] (a : ℝ),
      0 < a → (∀ᵐ x ∂ρ, ‖x‖ ≤ a) → ∫ x, x ∂ρ = 0 →
      (∀ i j : Fin (m + 1), i ≠ j → ∫ x, x i * x j ∂ρ = 0) →
      (∀ i j : Fin (m + 1), i ≤ j → ∫ x, x j ^ 2 ∂ρ ≤ ∫ x, x i ^ 2 ∂ρ) →
      ∀ n : ℕ, 1 ≤ n → a / Real.sqrt n ≤ c1 / ((m + 1 : ℕ) : ℝ) →
      a / Real.sqrt n ≤ Real.exp (-1) →
      ∀ β : ℝ, c2 * ((m + 1 : ℕ) : ℝ) ^ 3 * (a / Real.sqrt n) ^ 2 * |Real.log (a / Real.sqrt n)| ≤
        β ^ 2 →
      ∀ X : Set (EuclideanSpace ℝ (Fin (m + 1))), IsClosed X →
        (∀ x ∈ X, ∀ j, |x j| ≤ 2 * Real.sqrt (∫ y, y j ^ 2 ∂ρ + β ^ 2) *
          Real.sqrt |Real.log (a / Real.sqrt n)|) →
        ((((Measure.pi fun _ : Fin n => ρ).prod
            (stdGaussian (EuclideanSpace ℝ (Fin (m + 1))))).map
            (fun p => (Real.sqrt n)⁻¹ • ∑ i, p.1 i + β • p.2)) X).toReal ≤
          ∫ x, (gaussianReal 0 (∫ y, y (Fin.last m) ^ 2 ∂ρ + β ^ 2).toNNReal
              {t | ∃ s : ℝ, WithLp.toLp 2 (Function.update (WithLp.ofLp x) (Fin.last m) s) ∈ X ∧
                |t - s| ≤ c3 * ((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) * (a / Real.sqrt n) *
                  |Real.log (a / Real.sqrt n)|}).toReal
            ∂(((Measure.pi fun _ : Fin n => ρ).prod
              (stdGaussian (EuclideanSpace ℝ (Fin (m + 1))))).map
              (fun p => (Real.sqrt n)⁻¹ • ∑ i, p.1 i + β • p.2)) +
          c4 * (a / Real.sqrt n) := by sorry
