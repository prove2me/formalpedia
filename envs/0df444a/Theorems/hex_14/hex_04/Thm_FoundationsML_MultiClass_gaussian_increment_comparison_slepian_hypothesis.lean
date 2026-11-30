-- Prove2me | Theorems.hex_14.hex_04.Thm_FoundationsML_MultiClass_gaussian_increment_comparison_slepian_hypothesis
-- name    : FoundationsML.MultiClass.gaussian_increment_comparison_slepian_hypothesis
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:05:04.406241+00:00
-- url     : https://prove2.me/theorems/14045b53-ad1c-5b65-861d-c9315864349d
-- title:
--   Gaussian isometry and the increment comparison $\mathbb E|Z_1-Z_1'|^2\le\mathbb E|Z_2-Z_2'|^2$ (Koltchinskii–Panchenko (2.7))
-- statement:
--   In the proof of the Gaussian-complexity bound of their Theorem 1, Koltchinskii and Panchenko compare two Gaussian processes. Let $g_1,\dots,g_n,g$ be independent standard normal variables, let $\varphi$ be $L$-Lipschitz with values in $[0,1]$, and fix the values $x_i=f(X_i)$, $y_i=h(X_i)$ of two functions $f,h$ on the sample. For $\sigma,\sigma'\in\{-1,1\}$ put
--   $$
--   Z_1(f,\sigma)=\frac{\sigma}{\sqrt n}\sum_{i=1}^ng_i\,\varphi(f(X_i)),\qquad Z_2(f,\sigma)=\frac{L}{\sqrt n}\sum_{i=1}^ng_if(X_i)+\sigma g .
--   $$
--   Their inequality (2.7), the hypothesis of Slepian's lemma, states that
--   $$
--   \mathbb E\,|Z_1(f,\sigma)-Z_1(h,\sigma')|^2\ \le\ \mathbb E\,|Z_2(f,\sigma)-Z_2(h,\sigma')|^2 .
--   $$
--   We prove this, together with the Gaussian isometry it rests on:
--
--   1. **(isometry)** for every $m$ and every $a\in\mathbb R^m$, $\ \mathbb E\big(\sum_{i=1}^ma_ig_i\big)^2=\sum_{i=1}^ma_i^2$;
--   2. **(increment comparison (2.7))** for every $n\ge1$, $L$-Lipschitz $\varphi:\mathbb R\to[0,1]$, $x,y\in\mathbb R^n$ and $\sigma,\sigma'\in\{\pm1\}$, the displayed inequality holds.
--
--   Through Slepian's lemma, (2.7) yields $\mathbb E\|n^{-1}\sum g_i\delta_{X_i}\|_{\mathcal G_\varphi}\le L\,\mathbb E\|n^{-1}\sum g_i\delta_{X_i}\|_{\mathcal F}+n^{-1/2}\mathbb E|g|$, i.e. (2.8).
--
--   **Formalization Note** The Gaussian vector $(g_1,\dots,g_n,g)$ is the identity on $\mathbb R^{n+1}$ under $\prod\mathcal N(0,1)$ (`Measure.pi fun _ => gaussianReal 0 1`). Here $g_i$ is coordinate `Fin.castSucc i` and $g$ is coordinate `Fin.last n`. Lipschitz continuity is stated as $|\varphi(x)-\varphi(y)|\le L|x-y|$.
-- source:
--   Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1) (2002); arXiv:math/0405343, https://arxiv.org/abs/math/0405343, Section 2, proof of Theorem 1 (second bound), p. 7, inequality (2.7): E_g|Z1(f,sigma) - Z1(h,sigma')|^2 <= E_g|Z2(f,sigma) - Z2(h,sigma')|^2 with Z1(f,sigma) = sigma n^{-1/2} sum g_i phi(f(X_i)), Z2(f,sigma) = L(phi) n^{-1/2} sum g_i f(X_i) + sigma g

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory ProbabilityTheory Real
theorem gaussian_increment_comparison_slepian_hypothesis :
    (∀ (m : ℕ) (a : Fin m → ℝ),
      ∫ v : Fin m → ℝ, (∑ i, a i * v i) ^ 2 ∂(Measure.pi fun _ : Fin m => gaussianReal 0 1) =
        ∑ i, a i ^ 2) ∧
    ∀ (n : ℕ), 0 < n → ∀ (L : ℝ) (ϕ : ℝ → ℝ), (∀ x y, |ϕ x - ϕ y| ≤ L * |x - y|) →
      (∀ x, 0 ≤ ϕ x ∧ ϕ x ≤ 1) → ∀ (x y : Fin n → ℝ) (σ σ' : ℝ), (σ = 1 ∨ σ = -1) →
      (σ' = 1 ∨ σ' = -1) →
      ∫ v : Fin (n + 1) → ℝ,
          (σ / Real.sqrt n * ∑ i : Fin n, v (Fin.castSucc i) * ϕ (x i) -
            σ' / Real.sqrt n * ∑ i : Fin n, v (Fin.castSucc i) * ϕ (y i)) ^ 2
          ∂(Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 1) ≤
        ∫ v : Fin (n + 1) → ℝ,
          ((L / Real.sqrt n * ∑ i : Fin n, v (Fin.castSucc i) * x i + σ * v (Fin.last n)) -
            (L / Real.sqrt n * ∑ i : Fin n, v (Fin.castSucc i) * y i + σ' * v (Fin.last n))) ^ 2
          ∂(Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 1) := by sorry

end FoundationsML.MultiClass
