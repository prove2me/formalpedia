-- Prove2me | Theorems.hex_3c.hex_b6.Thm_RoughSurfaceScattering_vCorr_away_h1
-- name    : RoughSurfaceScattering.vCorr_away_h1
-- status  : Proved
-- author  : @もち
-- created : 2026-11-27T07:02:38.946648+00:00
-- url     : https://prove2.me/theorems/3cb630a6-7861-426f-ad9b-89e24152ca91
-- title:
--   The dipole correction $v_j$ is uniformly $H^1$-bounded away from $x_0$
-- statement:
--   For $\delta$ small and a $C^{2,\lambda}$ domain $D_0$ with $B_{2\delta}(x_0)\cap D^-\subseteq D_0\subseteq D^-$, the corrections
--   $$v_j(x)=c_\mu\int_{\partial D_0}\partial_{n(y)}\Phi_0(x,y)\,\big(\partial_{n_0}\Phi_0(y,x_j)+\partial_{n_0}\Phi_0(y,y_j)\big)\,ds(y)$$
--   satisfy $\sup_j\|v_j\|_{H^1(D_0\setminus\bar B_{3\delta/2}(x_0))}<\infty$.
--   *Proof idea.* Split the density with a cutoff at $x_0$. Near $x_0$ it is singular, but $x$ stays at distance $\ge\delta/2$, so that part of the kernel is smooth and the $L^1$ norms of the density are uniformly bounded. Away from $x_0$ the density is uniformly $C^{1,\alpha}$ on $\partial D_0$, and the double-layer potential of a $C^{1,\alpha}$ density is $C^1$ up to the boundary, with bounds in terms of the density norm (Colton–Kress).
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, proof of Theorem 5.3 (the correction v_j is a double-layer potential over ∂D_0 whose density is smooth away from x_0).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

theorem vCorr_away_h1 (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f)
    (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hf2 : IsC2Lambda lam f)
    (μ : ℝ) (s0 : ℝ) :
    ∃ δ0 > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < δ0 →
      ∀ D0 : Set R2, IsC2LambdaDomain lam D0 →
        Metric.ball (gpt f s0) (2 * δ) ∩ Dminus f ⊆ D0 → D0 ⊆ Dminus f →
          ∃ C : ℝ, ∀ j : ℕ, 1 ≤ j →
            h1Norm (D0 \ Metric.closedBall (gpt f s0) (3 * δ / 2))
              (vCorr μ D0 (normal f s0) (gpt f s0 - (δ / (j : ℝ)) • normal f s0)
                (gpt f s0 + (δ / (j : ℝ)) • normal f s0)) ≤ ENNReal.ofReal C := by sorry

end RoughSurfaceScattering
