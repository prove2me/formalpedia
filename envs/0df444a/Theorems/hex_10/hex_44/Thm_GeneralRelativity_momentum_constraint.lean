-- Prove2me | Theorems.hex_10.hex_44.Thm_GeneralRelativity_momentum_constraint
-- name    : GeneralRelativity.momentum_constraint
-- status  : Proved
-- author  : @BishopWolf
-- created : 2026-12-05T20:22:47.514059+00:00
-- url     : https://prove2.me/theorems/10440a3e-199d-5858-b60c-1ac4926b1530
-- title:
--   Vacuum momentum constraint for a unit-lapse slicing
-- statement:
--   Write a metric in adapted coordinates for a slicing — lapse one and vanishing shift, $g_{tt}=-1$, $g_{ti}=0$, $g_{ij}=h_{ij}$ — with inverse $g^{tt}=-1$, $g^{ti}=0$, $g^{ij}=h^{ij}$, and let $K_{ij}=-\tfrac12\partial_t h_{ij}$ be the extrinsic curvature, $K^i{}_j = h^{ik}K_{kj}$ its mixed form and $K = K^i{}_i$ its trace. If the mixed time-space component of the four-dimensional Ricci tensor vanishes, $${}^4R_{ti} = 0,$$ then the spatial divergence of the extrinsic curvature equals the gradient of its trace, $$D_j K^j{}_i = \partial_i K,$$ with $D_j K^j{}_i = \partial_j K^j{}_i + {}^{3}\Gamma^{j}_{jm}K^m{}_i - {}^{3}\Gamma^{m}_{ji}K^j{}_m$. This is the momentum constraint of the vacuum Einstein equations in the synchronous gauge: the equation the spatial metric must satisfy on an initial slice. No smoothness of $h$ or $h^{ij}$ is assumed; every derivative is a coordinate derivative, so the identity holds at every point where the derivatives exist.
-- source:
--   Wald, General Relativity (1984), §10.2 Eq. (10.2.12) (momentum constraint); Poisson, A Relativist's Toolkit (2004), §3.3.2; source file Gravitation/AdaptedSlicing.lean of the Physlib gravity branch

import Mathlib
import Definitions.hex_72.hex_bb.Def_AdaptedSlicing

theorem GeneralRelativity.momentum_constraint (h : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (ginv : (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (hinv : (Fin 4 → ℝ) → Fin 3 → Fin 3 → ℝ)
    (hcol : ∀ (y : Fin 4 → ℝ) (i : Fin 3), ginv y (Fin.succ i) 0 = 0)
    (hblk : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), ginv y (Fin.succ i) (Fin.succ j) = hinv y i j)
    (h00 : ∀ y : Fin 4 → ℝ, ginv y 0 0 = -1) (h0 : ∀ (y : Fin 4 → ℝ) (l : Fin 4), l ≠ 0 → ginv y 0 l = 0)
    (hsymm : ∀ (y : Fin 4 → ℝ) (i j : Fin 3), h y i j = h y j i)
    (x : Fin 4 → ℝ) (i : Fin 3)
    (hvac : adaptedRicci (adaptedMetric h) ginv x 0 (Fin.succ i) = 0) :
    spatialDivergenceMixedK h ginv hinv x i
      = extrinsicCurvatureTraceDeriv h ginv hinv (Fin.succ i) x := by sorry
