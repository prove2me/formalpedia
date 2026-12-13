-- Prove2me | Theorems.hex_15.hex_01.Thm_VSPSqrt_lemma_3_2
-- name    : VSPSqrt.lemma_3_2
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T19:39:20.677992+00:00
-- url     : https://prove2.me/theorems/1501b604-5ddd-59af-9ea7-9401b90d7244
-- title:
--   Lemma 3.2 — spectrum and kernel normalization
-- statement:
--   Let $n\ge4$ be even, $\nu$ the Haar law on half-dimensional subspaces, and $\sigma_{\rm u}$ the uniform law on $S^{n-1}$. Then:
--
--   1. For every $k$ and every half-dimensional $H$, $K_k(\cdot,H)$ is a spherical harmonic of degree $2k$.
--   2. If $h$ is a spherical harmonic of odd degree, then $\mathcal Rh(H)=\mathcal R^-h(H)=0$ for every half-dimensional $H$.
--   3. If $k\ge1$ and $h=f_{2k}$ is a spherical harmonic of degree $2k$, then
--   $$\|\mathcal Rh\|_{L^2(\nu)}^2=\mathfrak a_k\|h\|_{L^2(\sigma_{\rm u})}^2,\qquad \mathcal R^-h=(-1)^k\mathcal Rh\ \ \nu\text{-a.e.},$$
--   $$\mathcal Rh(H)=\int h(x)K_k(x,H)\,d\sigma_{\rm u}(x)\quad\text{for every half-dimensional }H.$$
--   4. Images of distinct degrees are orthogonal: for harmonics $h,h'$ of degrees $j\ne j'$, $\int\mathcal Rh\,\mathcal Rh'\,d\nu=0$.
--   5. For $k\ge1$, $\mathfrak a_{k+1}\le\mathfrak a_k$, and
--   $$\mathfrak a_k\le\Bigl(\frac{2k}{n-1}\Bigr)^k .$$
--
--   This is the exact spectral description of the half-dimensional subspace transform. It gives the harmonic truncation of Lemma 3.3.
-- source:
--   C. Wang, "Tight Bounds on the Randomized Communication Complexity of Vector-in-Subspace", arXiv:2610.30052 (2026), https://arxiv.org/abs/2610.30052, Section 3.1, Lemma 3.2, eqs. (3.3)–(3.5), p. 7

import Mathlib
import Definitions.hex_a3.hex_30.Def_VSPSqrt_Sphere

open MeasureTheory ProbabilityTheory Complex

namespace VSPSqrt
theorem lemma_3_2 (n : ℕ) (hn : Even n) (hn4 : 4 ≤ n) :
    (∀ (k : ℕ) (H : Submodule ℝ (Vec n)), Module.finrank ℝ H = n / 2 →
      IsSphericalHarmonic n (2 * k) (fun x => Kk n k x H)) ∧
    (∀ (j : ℕ) (h : Vec n → ℝ), Odd j → IsSphericalHarmonic n j h →
      ∀ H : Submodule ℝ (Vec n), Module.finrank ℝ H = n / 2 →
        radon n h H = 0 ∧ radonPerp n h H = 0) ∧
    (∀ (k : ℕ) (h : Vec n → ℝ), 1 ≤ k → IsSphericalHarmonic n (2 * k) h →
      ∫ H, radon n h H ^ 2 ∂(grassLaw n) = aCoef n k * ∫ x, h x ^ 2 ∂(sigmaU n) ∧
      (∀ᵐ H ∂(grassLaw n), radonPerp n h H = (-1) ^ k * radon n h H) ∧
      ∀ H : Submodule ℝ (Vec n), Module.finrank ℝ H = n / 2 →
        radon n h H = ∫ x, h x * Kk n k x H ∂(sigmaU n)) ∧
    (∀ (j j' : ℕ) (h h' : Vec n → ℝ), j ≠ j' → IsSphericalHarmonic n j h →
      IsSphericalHarmonic n j' h' →
        ∫ H, radon n h H * radon n h' H ∂(grassLaw n) = 0) ∧
    (∀ k : ℕ, 1 ≤ k → aCoef n (k + 1) ≤ aCoef n k) ∧
    (∀ k : ℕ, 1 ≤ k → aCoef n k ≤ (2 * (k : ℝ) / ((n : ℝ) - 1)) ^ k) := by sorry
end VSPSqrt
