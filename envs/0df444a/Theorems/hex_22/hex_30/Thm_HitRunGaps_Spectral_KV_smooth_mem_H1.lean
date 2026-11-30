-- Prove2me | Theorems.hex_22.hex_30.Thm_HitRunGaps_Spectral_KV_smooth_mem_H1
-- name    : HitRunGaps.Spectral.KV.smooth_mem_H1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:58:16.371723+00:00
-- url     : https://prove2.me/theorems/22306aa0-d882-579e-a050-0ab67218c1c7
-- title:
--   Restrictions of $C^1$ functions belong to $H^1(K)$
-- statement:
--   Let $K\subset\mathbb R^n$ be bounded and open and let $g:\mathbb R^n\to\mathbb R$ be continuously differentiable. Then $g|_K$ belongs to the Sobolev space $H^1(K)$: there is $u\in H^1(K)$ whose $L^2(K)$ class is $g$ and whose weak partial derivatives are the classical partial derivatives $\partial_ig$, almost everywhere on $K$.
--
--   This lets smooth test functions (linear functions, dilations) be inserted into the variational Poincaré constant.
--
--   **Formalization Note** Throughout, $K\subset\mathbb R^n$ is the platform carrier `Space n` $=\mathbb R^n$ with Lebesgue measure; $L^2(K)$ means `Lp ℝ 2 (volume.restrict K)`, `poincare K` is the platform's least Poincaré constant over the domain Sobolev class $H^1(K)$, `covarianceNorm K` is $\|\mathrm{Cov}(\pi_K)\|_{op}$ for the uniform law $\pi_K$, and `CertBound`, `TestGradLimit`, `frob`, `tr`, `skew`, `gaugeAt` are from the definition file `HitRunGaps_Spectral_KV_Cert`.
-- source:
--   Evans, Partial Differential Equations, 2nd ed., §5.2; used in Kook–Vempala, Spectral Gaps of Hit-and-Run and Coordinate Hit-and-Run, STOC 2027 submission #207 (https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/207.pdf), §3 (p. 9).

import Definitions.hex_21.hex_ab.Def_HitRunGaps_Spectral_KV_Cert

open MeasureTheory
open scoped Convolution
noncomputable section

namespace HitRunGaps.Spectral.KV

theorem smooth_mem_H1 {n : ℕ} {K : Set (Space n)} (hopen : IsOpen K)
    (hbdd : Bornology.IsBounded K) (g : Space n → ℝ) (hg : ContDiff ℝ 1 g) :
    ∃ u : H1 K, (fun y => u.val y) =ᵐ[volume.restrict K] g ∧
      ∀ i, (fun y => u.grad i y) =ᵐ[volume.restrict K] HunterPDE.Shared.partialDeriv g i := by sorry

end HitRunGaps.Spectral.KV
