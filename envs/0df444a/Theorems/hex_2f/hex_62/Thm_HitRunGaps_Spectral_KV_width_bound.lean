-- Prove2me | Theorems.hex_2f.hex_62.Thm_HitRunGaps_Spectral_KV_width_bound
-- name    : HitRunGaps.Spectral.KV.width_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:58:15.255803+00:00
-- url     : https://prove2.me/theorems/2f62ff64-54f8-5e32-9b24-a317e0c14f29
-- title:
--   Width lower bound: $|x-y|^2\le 1024\,n^2\min(C_{PI}(K),\|\mathrm{Cov}\,\pi_K\|_{op})$
-- statement:
--   Let $n\ge1$ and let $K\subset\mathbb R^n$ be bounded, open and convex, with uniform probability $\pi_K$. For all $x,y\in K$,
--   $$|x-y|^2\le 1024\,n^2\,C_{PI}(K)\qquad\text{and}\qquad |x-y|^2\le 1024\,n^2\,\|\mathrm{Cov}(\pi_K)\|_{op}.$$
--
--   Equivalently, with $v=(y-x)/|y-x|$, the variance of the linear function $z\mapsto\langle v,z\rangle$ under $\pi_K$ is at least $|x-y|^2/(1024n^2)$; the Poincaré inequality applied to this linear function and the definition of the covariance give the two bounds. It is the quantitative form of the facts that $\operatorname{diam}K\lesssim n\|\mathrm{Cov}\|_{op}^{1/2}$ and $C_{PI}\ge\|\mathrm{Cov}\|_{op}$ used in the proof of the main theorem.
--
--   **Formalization Note** Throughout, $K\subset\mathbb R^n$ is the platform carrier `Space n` $=\mathbb R^n$ with Lebesgue measure; $L^2(K)$ means `Lp ℝ 2 (volume.restrict K)`, `poincare K` is the platform's least Poincaré constant over the domain Sobolev class $H^1(K)$, `covarianceNorm K` is $\|\mathrm{Cov}(\pi_K)\|_{op}$ for the uniform law $\pi_K$, and `CertBound`, `TestGradLimit`, `frob`, `tr`, `skew`, `gaugeAt` are from the definition file `HitRunGaps_Spectral_KV_Cert`.
-- source:
--   Kook–Vempala, Spectral Gaps of Hit-and-Run and Coordinate Hit-and-Run, STOC 2027 submission #207 (https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/207.pdf), proof of Theorem 1.1 (p. 7: $C_{PI}\ge\|\mathrm{cov}_\pi\|_{op}$) and Theorem 3.1 (p. 10: diameter bound $\sup_K|x|\lesssim n\|\mathrm{cov}_\pi\|_{op}^{1/2}$, [KLS95, Thm 4.1]).

import Definitions.hex_21.hex_ab.Def_HitRunGaps_Spectral_KV_Cert

open MeasureTheory
open scoped Convolution
noncomputable section

namespace HitRunGaps.Spectral.KV

theorem width_bound {n : ℕ} (hn : 1 ≤ n) {K : Set (Space n)} (hopen : IsOpen K)
    (hbdd : Bornology.IsBounded K) (hconv : Convex ℝ K) {x y : Space n}
    (hx : x ∈ K) (hy : y ∈ K) :
    ENNReal.ofReal (‖x - y‖ ^ 2) ≤ 1024 * (n : ENNReal) ^ 2 * poincare K ∧
    ENNReal.ofReal (‖x - y‖ ^ 2) ≤ 1024 * (n : ENNReal) ^ 2 * covarianceNorm K := by sorry

end HitRunGaps.Spectral.KV
