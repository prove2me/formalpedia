-- Prove2me | Theorems.hex_0c.hex_83.Thm_BrickworkPorterThomas_Convergence_tv_le_fourier_smoothing
-- name    : BrickworkPorterThomas.Convergence.tv_le_fourier_smoothing
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:27:55.839452+00:00
-- url     : https://prove2.me/theorems/0c83dc6c-cc2f-57c4-b3f9-d648a62f8b64
-- title:
--   Total variation via smoothing and a frequency-window L1 bound
-- statement:
--   This is a smoothing inequality: it bounds total variation by the $L^1$ norm of the difference of characteristic functions over a bounded frequency window, plus tail and smoothing errors.
--
--   There are absolute constants $c_Z,m_Z>0$ with the following property. Let $\mu,\nu$ be probability measures on $\mathbb R$, with characteristic functions $\hat\mu(t)=\int e^{itx}\,d\mu(x)$ and $\hat\nu$. Let $L\in\mathbb R$ and $\sigma,A>0$, and suppose that both measures are Lipschitz under translation: for every $s\in\mathbb R$,
--
--   $$
--   d_{TV}\big(\mu,\mu(\cdot-s)\big)\le L|s|,\qquad d_{TV}\big(\nu,\nu(\cdot-s)\big)\le L|s|.
--   $$
--
--   Then
--
--   $$
--   d_{TV}(\mu,\nu)\le 2Lm_Z\sigma+c_ZA\int_{-2/\sigma}^{2/\sigma}|\hat\mu(t)-\hat\nu(t)|\,dt+\mu\big(\{|x|>A/2\}\big)+\nu\big(\{|x|>A/2\}\big)+\frac{4m_Z\sigma}{A}.
--   $$
--
--   Here $d_{TV}(P,Q)=\sup_E|P(E)-Q(E)|$. The inequality is the smoothing step behind Theorems 2.8 and 5.1 of the source. Both measures are convolved with $\sigma Z$, where $Z$ is a fixed probability density with finite first absolute moment $m_Z$ and characteristic function supported in $[-2,2]$. The translation regularity pays $Lm_Z\sigma$ per measure for the smoothing. The smoothed densities are recovered by Fourier inversion, which bounds their difference uniformly on $[-A,A]$ by the frequency integral; the mass outside $[-A,A]$ is controlled by the two tails and by $\Pr[\sigma|Z|\ge A/2]\le 2m_Z\sigma/A$.
--
--   **Formalization Note** This is the corrected form of `tv_le_fourier`. In that statement the integral over the window has no closing parenthesis, so it also absorbs the tail and smoothing terms. Here the integral is parenthesised.
-- source:
--   Sen, Hunter-Jones, Local random quantum circuits converge to the Porter-Thomas distribution in polynomial depth, STOC 2027 submission #118, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/118.pdf, Theorem 2.8 (p. 7) and Theorem 5.1 (pp. 14–15)

import Mathlib
import Definitions.hex_db.hex_6d.Def_FoundationsRL_DECLower_tvDist

namespace BrickworkPorterThomas.Convergence

open MeasureTheory

theorem tv_le_fourier_smoothing : ∃ cZ mZ : ℝ, 0 < cZ ∧ 0 < mZ ∧
    ∀ (μ ν : Measure ℝ) (Lip σ A : ℝ), IsProbabilityMeasure μ → IsProbabilityMeasure ν →
      0 < σ → 0 < A →
      (∀ s : ℝ, FoundationsRL.DECLower.tvDist μ (μ.map (· + s)) ≤ Lip * |s|) →
      (∀ s : ℝ, FoundationsRL.DECLower.tvDist ν (ν.map (· + s)) ≤ Lip * |s|) →
      FoundationsRL.DECLower.tvDist μ ν ≤
        2 * Lip * mZ * σ +
          cZ * A * (∫ t in Set.Icc (-(2 / σ)) (2 / σ), ‖charFun μ t - charFun ν t‖) +
          (μ {x | A / 2 < |x|}).toReal + (ν {x | A / 2 < |x|}).toReal + 4 * mZ * σ / A := by sorry

end BrickworkPorterThomas.Convergence
