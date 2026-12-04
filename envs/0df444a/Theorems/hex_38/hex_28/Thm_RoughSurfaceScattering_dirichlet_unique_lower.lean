-- Prove2me | Theorems.hex_38.hex_28.Thm_RoughSurfaceScattering_dirichlet_unique_lower
-- name    : RoughSurfaceScattering.dirichlet_unique_lower
-- status  : Open
-- author  : @もち
-- created : 2026-12-03T12:19:47.21547+00:00
-- url     : https://prove2.me/theorems/38286040-8f98-528c-bf90-c93ecf1b226b
-- title:
--   Uniqueness of the Dirichlet problem below a rough surface (Lemma 2.6)
-- statement:
--   Let $f\in BC^{1,1}(\mathbb R)$, $k>0$, $D^-=\{x_2<f(x_1)\}$. If $w\in C^2(D^-)$ solves $\Delta w+k^2w=0$ in $D^-$, is $BC^1$ on the strip $\overline{D^-}\setminus U^-_h$ ($h<\inf f$), grows at most polynomially in $|x_2|$, satisfies the downward propagating radiation condition (DPRC) and $w=0$ on $\Gamma$, then $w\equiv0$ in $D^-$. (Mirror image of the upper statement under $x_2\mapsto -x_2$.)
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Lemma 2.6 (uniqueness of the Dirichlet problem), from S. N. Chandler-Wilde and B. Zhang, A uniqueness result for scattering by infinite rough surfaces, SIAM J. Appl. Math. 58 (1998) 1774-1790 (reflected to the lower domain x2 -> -x2).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

/-- Uniqueness for the Dirichlet problem in the domain below the rough surface Γ = graph f
(Chandler-Wilde–Zhang 1998): a Helmholtz solution with k > 0 that is C² in the domain, BC¹ in the
strip next to Γ, of at most polynomial growth in x₂, satisfies the radiation condition and
vanishes on Γ, is identically zero. -/
theorem dirichlet_unique_lower (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k)
    (w : R2 → ℂ) (h : ℝ) (hh : h < finf f) (Dw : R2 → (R2 →L[ℝ] ℂ))
    (hc : ContDiffOn ℝ 2 w (Dminus f)) (hb : IsBC1On (stripMinus f h) w Dw)
    (hH : IsHelmholtzOn (Dminus f) k w)
    (hgr : ∃ β C : ℝ, ∀ x ∈ Dminus f, 1 ≤ |x 1| → |x 1| ^ β * ‖w x‖ ≤ C)
    (hrc : IsDPRC (Dminus f) k w) (hw : ∀ s, w (gpt f s) = 0) :
    ∀ x ∈ Dminus f, w x = 0 := by
  sorry

end RoughSurfaceScattering
