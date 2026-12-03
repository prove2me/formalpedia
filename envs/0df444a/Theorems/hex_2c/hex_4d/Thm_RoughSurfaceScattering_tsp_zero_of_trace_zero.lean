-- Prove2me | Theorems.hex_2c.hex_4d.Thm_RoughSurfaceScattering_tsp_zero_of_trace_zero
-- name    : RoughSurfaceScattering.tsp_zero_of_trace_zero
-- status  : Open
-- author  : @もち
-- created : 2026-12-03T07:49:07.351146+00:00
-- url     : https://prove2.me/theorems/2c4d5b1f-3dae-5008-bfd6-7296ed0af18e
-- title:
--   A homogeneous TSP solution with zero trace on the interface vanishes
-- statement:
--   Let $(u_+,u_-)$ solve the homogeneous TSP ($g_1=g_2=0$) under (2.2), with growth only at infinity. If $u_-=0$ on $\Gamma$, then $u_+=0$ in $D^+$ and $u_-=0$ in $D^-$.
--   *Proof (paper).* By the transmission condition $u_+=u_-=0$ on $\Gamma$. By Lemma 2.6, $u_\pm(x)=\pm\int_\Gamma\partial G^{(\pm)}(x,y)/\partial n(y)\,u_\pm(y)\,ds(y)$ in $D^\pm$, which vanishes.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Section 3, proof of Theorem 3.3, last step: Lemma 2.6 ([42, Lemma 2.4]).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

/-- End of the proof of Theorem 3.3 (via Lemma 2.6, [42, Lemma 2.4]): a solution of the
homogeneous TSP whose trace on `Γ` vanishes is zero in `D^±`. -/
theorem tsp_zero_of_trace_zero (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp km μ : ℝ)
    (hpar : ParamCond kp km μ) (wp wm : R2 → ℂ) (hp hm : ℝ) (Dwp Dwm : R2 → (R2 →L[ℝ] ℂ))
    (hhp : fsup f < hp) (hhm : hm < finf f)
    (hcp : ContDiffOn ℝ 2 wp (Dplus f)) (hcm : ContDiffOn ℝ 2 wm (Dminus f))
    (hbp : IsBC1On (stripPlus f hp) wp Dwp) (hbm : IsBC1On (stripMinus f hm) wm Dwm)
    (hHp : IsHelmholtzOn (Dplus f) kp wp) (hHm : IsHelmholtzOn (Dminus f) km wm)
    (ht1 : ∀ s, wp (gpt f s) - wm (gpt f s) = 0)
    (ht2 : ∀ s, Dwp (gpt f s) (normal f s) - (μ : ℂ) * Dwm (gpt f s) (normal f s) = 0)
    (hgr : ∃ β C : ℝ, (∀ x ∈ Dplus f, 1 ≤ |x 1| → |x 1| ^ β * ‖wp x‖ ≤ C) ∧
      ∀ x ∈ Dminus f, 1 ≤ |x 1| → |x 1| ^ β * ‖wm x‖ ≤ C)
    (hup : IsUPRC (Dplus f) kp wp) (hdm : IsDPRC (Dminus f) km wm)
    (hw : ∀ s, wm (gpt f s) = 0) :
    (∀ x ∈ Dplus f, wp x = 0) ∧ ∀ x ∈ Dminus f, wm x = 0 := by
  sorry

end RoughSurfaceScattering
