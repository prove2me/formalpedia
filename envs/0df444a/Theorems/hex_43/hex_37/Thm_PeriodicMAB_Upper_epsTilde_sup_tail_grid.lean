-- Prove2me | Theorems.hex_43.hex_37.Thm_PeriodicMAB_Upper_epsTilde_sup_tail_grid
-- name    : PeriodicMAB.Upper.epsTilde_sup_tail_grid
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T06:44:23.340935+00:00
-- url     : https://prove2.me/theorems/43376a8c-cf81-5fd4-a0a4-519df888bc36
-- title:
--   Uniform noise periodogram tail via an $M$-point frequency grid
-- statement:
--   Uniform tail bound for the periodogram of the stage-one noise, obtained by sampling the frequency domain on a regular grid.
--
--   Let $\epsilon_1,\epsilon_2,\dots$ be independent noises, each sub-Gaussian with variance proxy $\sigma^2>0$ (Assumption 2). Fix $n\ge 1$, an arm index $k$, and the stage-one block of epochs $s\in\{nk+1,\dots,n(k+1)\}$. For a frequency $v\in\mathbb R$ let
--
--   $$\tilde\epsilon_k(v)=\frac1n\sum_{s=nk+1}^{n(k+1)}\epsilon_s\,e^{-2\pi i v s}$$
--
--   be the discrete Fourier transform of the noise (display (4) of the paper). Then for every integer $M\ge n$ and every $\delta>0$,
--
--   $$\mathbb P\Big(\exists\, v\in\mathbb R:\ |\tilde\epsilon_k(v)|\ge\delta\Big)\;\le\;4M\exp\!\Big(-\frac{n\,\delta^2\,(M-n+1)}{4\sigma^2 M}\Big).$$
--
--   The bound controls the noise periodogram at all frequencies at once, which is the core of Lemma 1 (take $M=12n$) and of the noise estimate behind Lemma 7 (take $M=50n$). It plays the role of the paper's discretisation inequality (B-5), but the discretisation step does not use Bernstein's inequality for polynomials: for a trigonometric polynomial with $n$ consecutive frequencies, its modulus at any point is at most $\sqrt{M/(M-n+1)}$ times its maximal modulus on the grid $\{j/M: 0\le j<M\}$.
--
--   **Formalization Note** The event is the set of sample points $\omega$ for which some real $v$ satisfies $\delta\le\|\tilde\epsilon_k(v)(\omega)\|$; the probability is the (outer) measure of that set. The noise hypothesis is the structure `IsSubGaussianNoise` (independence plus Mathlib's `HasSubgaussianMGF` with proxy $\sigma^2$).
-- source:
--   Chen, Wang, Wang, Learning and Optimization with Seasonal Patterns, arXiv:2005.08088v4, Appendix B.2, proof of Lemma 1, pp. 30-32, displays (B-3)-(B-5) (variant of (B-5) with an M-point grid; used for Lemma 1 and Lemma 7)

import Mathlib
import Definitions.hex_16.hex_be.Def_PeriodicMAB_Upper_Model
import Definitions.hex_81.hex_a6.Def_PeriodicMAB_Upper_Spectral

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

namespace PeriodicMAB.Upper

/-- Uniform tail bound for the stage-one noise DFT, obtained from a grid of `M ≥ n` frequencies:
`P(∃ v ∈ ℝ, δ ≤ |ε̃_k(v)|) ≤ 4M exp(−n δ² (M − n + 1)/(4σ² M))`. -/
theorem epsTilde_sup_tail_grid {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ε : ℕ → Ω → ℝ) (σ : ℝ≥0) (hσ : 0 < σ) (hε : IsSubGaussianNoise P ε σ)
    (n k M : ℕ) (hn : 1 ≤ n) (hM : n ≤ M) (δ : ℝ) (hδ : 0 < δ) :
    P {ω | ∃ v : ℝ, δ ≤ ‖epsTilde ε n k v ω‖} ≤
      ENNReal.ofReal (4 * M * Real.exp (-(n * δ ^ 2 * ((M - n + 1 : ℕ) : ℝ) /
        (4 * (σ : ℝ) ^ 2 * M)))) := by sorry

end PeriodicMAB.Upper
