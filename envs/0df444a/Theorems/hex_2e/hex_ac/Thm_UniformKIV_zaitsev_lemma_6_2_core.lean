-- Prove2me | Theorems.hex_2e.hex_ac.Thm_UniformKIV_zaitsev_lemma_6_2_core
-- name    : UniformKIV.zaitsev_lemma_6_2_core
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T09:26:09.283046+00:00
-- url     : https://prove2.me/theorems/2eac8fcc-e5c3-538c-b0d1-ab1562ae2b05
-- title:
--   Zaitsev's Lemma 6.2, one-dimensional core: near-Gaussian densities and closed sets
-- statement:
--   For all constants $C_0,C_3,C_4>0$ there are constants $c_1,c_2,c_3,c_4>0$ with the following property. Let $k\ge1$ be an integer, $0<\tau\le\min\{c_1/k,\,e^{-1}\}$, $L=|\ln\tau|$, and let $\sigma>0$ with
--
--   $$\sigma^2\ge c_2\,k^3\tau^2L .$$
--
--   Let $u$ be a probability density on $\mathbb R$ and $a\in\mathbb R$ with $|a|\le C_0k\tau L$, and suppose that for $|t|\le4\sigma L^{1/2}$
--
--   $$u(t+a)=\frac1{\sqrt{2\pi}\,\sigma}\exp\Big\{-\frac{t^2}{2\sigma^2}+\theta\Big(C_3\tau+C_4\frac{k^{3/2}\tau L^{1/2}}{\sigma}\Big(1+\frac{t^2}{\sigma^2}\Big)\Big)\Big\},\qquad|\theta|\le1 .$$
--
--   Let $U$ be the law with density $u$ and $W=N(0,\sigma^2)$. Then for every closed set $A\subseteq[-2\sigma L^{1/2},2\sigma L^{1/2}]$
--
--   $$U\{A\}\le W\{A^{\varepsilon}\}+c_4\tau,\qquad \varepsilon=c_3\,k^{3/2}\tau L,$$
--
--   where $A^{\varepsilon}=\{t:\exists s\in A,\ |t-s|\le\varepsilon\}$.
--
--   This is the one-dimensional content of Zaitsev's Lemma 6.2. In the source, $u$ is the conditional density $U_k$ of the last coordinate of the smoothed sum, $a=a_k$ and the hypothesis is (6.2)–(6.3) of Lemma 6.1; the proof (6.12)–(6.35) uses nothing else about $u$. The constants $C_0,C_3,C_4$ are those of Lemma 6.1 ($C_0=11.52$, $C_3=c_{18}$, $C_4=c_{19}$), and $c_1,\dots,c_4$ play the roles of $c_{21},c_{23},c_{24},c_{25}$.
--
--   **Formalization Note.** The representation with $|\theta|\le1$ is stated as an upper and a lower bound for $u(t+a)$; $U\{A\}$ is $\int_A u$, and $A^{\varepsilon}$ is the closed $\varepsilon$-neighbourhood, which contains the source's open one.
-- source:
--   A. Yu. Zaitsev, Estimates of the Lévy–Prokhorov distance in the multivariate central limit theorem for random variables with finite exponential moments, Teor. Veroyatn. Primen. 31(2) (1986) 246–265, Lemma 6.2 and its proof, pp. 260–263 (inequalities (6.12)–(6.35)), which uses only (6.2) and (6.3) of Lemma 6.1 (p. 259) and that H_k is a probability law.

import Mathlib

open MeasureTheory ProbabilityTheory

theorem UniformKIV.zaitsev_lemma_6_2_core :
    ∀ C0 C3 C4 : ℝ, 0 < C0 → 0 < C3 → 0 < C4 →
    ∃ c1 c2 c3 c4 : ℝ, 0 < c1 ∧ 0 < c2 ∧ 0 < c3 ∧ 0 < c4 ∧
      ∀ (k : ℕ) (τ σ : ℝ), 1 ≤ k → 0 < τ → τ ≤ c1 / k → τ ≤ Real.exp (-1) → 0 < σ →
      c2 * (k : ℝ) ^ 3 * τ ^ 2 * |Real.log τ| ≤ σ ^ 2 →
      ∀ u : ℝ → ℝ, Measurable u → (∀ t, 0 ≤ u t) → Integrable u → ∫ t, u t = 1 →
      ∀ ak : ℝ, |ak| ≤ C0 * k * τ * |Real.log τ| →
      (∀ t : ℝ, |t| ≤ 4 * σ * Real.sqrt |Real.log τ| →
        u (t + ak) ≤ (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-t ^ 2 / (2 * σ ^ 2) +
          (C3 * τ + C4 * k * Real.sqrt k * τ * Real.sqrt |Real.log τ| / σ * (1 + t ^ 2 / σ ^ 2))) ∧
        (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-t ^ 2 / (2 * σ ^ 2) -
          (C3 * τ + C4 * k * Real.sqrt k * τ * Real.sqrt |Real.log τ| / σ * (1 + t ^ 2 / σ ^ 2))) ≤
          u (t + ak)) →
      ∀ A : Set ℝ, IsClosed A →
        A ⊆ Set.Icc (-(2 * σ * Real.sqrt |Real.log τ|)) (2 * σ * Real.sqrt |Real.log τ|) →
        ∫ t in A, u t ≤
          (gaussianReal 0 (σ ^ 2).toNNReal
            {t | ∃ s ∈ A, |t - s| ≤ c3 * k * Real.sqrt k * τ * |Real.log τ|}).toReal + c4 * τ := by sorry
