-- Prove2me | Theorems.hex_1f.hex_f5.Thm_BrickworkPorterThomas_Convergence_plancherel_of_integrable
-- name    : BrickworkPorterThomas.Convergence.plancherel_of_integrable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:43:01.111895+00:00
-- url     : https://prove2.me/theorems/1ff51c52-ee58-5535-bbbc-1a9db58aba0a
-- title:
--   Plancherel identity for integrable functions with square-integrable Fourier transform
-- statement:
--   Let $h:\mathbb R\to\mathbb C$ be Lebesgue integrable and let $\hat h(\xi)=\int_{\mathbb R}h(x)e^{-2\pi i x\xi}\,dx$ be its (unitarily normalized) Fourier transform. If $\hat h\in L^2(\mathbb R)$, then $h\in L^2(\mathbb R)$ and
--
--   $$\|h\|_{L^2}=\|\hat h\|_{L^2}.$$
--
--   This is the form of Plancherel's theorem used in the proof of the Fourier concentration bound for total variation (Theorem 2.8 of the source), where $h=f-g$ is a difference of probability densities: such $h$ is integrable but not assumed square integrable, and the conclusion $h\in L^2$ is part of the statement.
--
--   **Formalization Note** Mathlib's Plancherel theorem is stated for the $L^2$ Fourier transform; this statement transfers it to the integral Fourier transform `𝓕` of an integrable function, with the $L^2$ norms written as `eLpNorm _ 2`.
-- source:
--   Sen, Hunter-Jones, Local random quantum circuits converge to the Porter-Thomas distribution in polynomial depth, STOC 2027 submission #118, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/118.pdf, Theorem 2.8 (p. 7), Plancherel step

import Mathlib

open MeasureTheory FourierTransform

namespace BrickworkPorterThomas.Convergence

theorem plancherel_of_integrable (h : ℝ → ℂ) (hi : Integrable h) (h2 : MemLp (𝓕 h) 2) :
    MemLp h 2 ∧ eLpNorm h 2 volume = eLpNorm (𝓕 h) 2 volume := by sorry

end BrickworkPorterThomas.Convergence
