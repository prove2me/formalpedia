-- Prove2me | Theorems.hex_00.hex_d8.Thm_HitRunGaps_Spectral_KV_residual_bound
-- name    : HitRunGaps.Spectral.KV.residual_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:58:16.447456+00:00
-- url     : https://prove2.me/theorems/00d8bb64-041c-55ab-8871-6a4ec71492f8
-- title:
--   Residual bound: $\|h\|_2^2\le\frac{4(128D^2+32n^2P)}{r^2}\sum_{i<j}\|G_{ij}\|_2^2$ when $\nabla h=\operatorname{div}G$
-- statement:
--   Let $n\ge1$ and $K\subset\mathbb R^n$ bounded, open and convex with $B(c,r)\subseteq K\subseteq\bar B(c,D)$, $r>0$, and $C_{PI}(K)\le P$, $P\ge0$. Let $h\in L^2(K)$ with $\int_Kh=0$ and let $G=(G_{ij})$ be an antisymmetric matrix of $L^2(K)$ functions with $\nabla h=\operatorname{div}G$ in the sense of distributions ($\int_Kh\,\partial_i\varphi=\sum_j\int_KG_{ij}\partial_j\varphi$ for test functions $\varphi$). Then
--   $$\|h\|_2^2\le\frac{4\,(128D^2+32n^2P)}{r^2}\sum_{i<j}\|G_{ij}\|_2^2 .$$
--
--   This combines the weighted estimate $\|\delta\nabla h\|_2\le2\|G\|$ of Lemma B.5 with an improved Poincaré inequality on the convex body; no $H^1$ regularity of $h$ is assumed.
--
--   **Formalization Note** Throughout, $K\subset\mathbb R^n$ is the platform carrier `Space n` $=\mathbb R^n$ with Lebesgue measure; $L^2(K)$ means `Lp ℝ 2 (volume.restrict K)`, `poincare K` is the platform's least Poincaré constant over the domain Sobolev class $H^1(K)$, `covarianceNorm K` is $\|\mathrm{Cov}(\pi_K)\|_{op}$ for the uniform law $\pi_K$, and `CertBound`, `TestGradLimit`, `frob`, `tr`, `skew`, `gaugeAt` are from the definition file `HitRunGaps_Spectral_KV_Cert`.
-- source:
--   Kook–Vempala, Spectral Gaps of Hit-and-Run and Coordinate Hit-and-Run, STOC 2027 submission #207 (https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/207.pdf), Lemma B.5 (p. 15) combined with Corollary 3.2 / Theorem 3.1 (pp. 9–10).

import Definitions.hex_21.hex_ab.Def_HitRunGaps_Spectral_KV_Cert

open MeasureTheory
open scoped Convolution
noncomputable section

namespace HitRunGaps.Spectral.KV

theorem residual_bound {n : ℕ} (hn : 1 ≤ n) {K : Set (Space n)} (hopen : IsOpen K)
    (hbdd : Bornology.IsBounded K) (hconv : Convex ℝ K) {c : Space n} {r D P : ℝ}
    (hr : 0 < r) (hball : Metric.ball c r ⊆ K) (hD : K ⊆ Metric.closedBall c D)
    (hP0 : 0 ≤ P) (hP : poincare K ≤ ENNReal.ofReal P)
    (h : L2 K) (hh : centered h) (G : Fin n → Fin n → L2 K) (hG : ∀ i j, G i j = -G j i)
    (heq : GradEqDiv h G) :
    ‖h‖ ^ 2 ≤ 4 * (128 * D ^ 2 + 32 * (n : ℝ) ^ 2 * P) / r ^ 2 * antiEnergy G := by sorry

end HitRunGaps.Spectral.KV
