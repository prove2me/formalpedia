-- Prove2me | Theorems.hex_11.hex_c2.Thm_RoughSurfaceScattering_small_circle_limit
-- name    : RoughSurfaceScattering.small_circle_limit
-- status  : Proved
-- author  : @もち
-- created : 2026-11-27T14:32:18.490707+00:00
-- url     : https://prove2.me/theorems/11c23bb4-88ce-5c31-84c2-1f7d06c40a0c
-- title:
--   Small-circle limit at the pole of the half-plane Green function
-- statement:
--   Let $v$ be $C^2$ near $x$, with $x_2<h$, and $G(x,y)=\Phi_k(x,y)-\Phi_k(x,y')$. Then
--   $$\lim_{\varepsilon\to0^+}\int_0^{2\pi}\big(v\,\partial_\rho G-G\,\partial_\rho v\big)(x+\varepsilon e_\psi)\,\varepsilon\,d\psi=-v(x).$$
--   *Proof idea.* Near $x$, $\Phi_k(x,y)=\frac1{2\pi}\log\frac1{|x-y|}+O(|x-y|^2\log|x-y|)+\text{smooth}$, so $\partial_\rho\Phi_k=-\frac1{2\pi\varepsilon}+O(\varepsilon|\log\varepsilon|)$, and the reflected term is smooth. Hence $\varepsilon\int v\,\partial_\rho G\to-v(x)$, while $\varepsilon\int G\,\partial_\rho v=O(\varepsilon\log\varepsilon)\to0$.
-- source:
--   Green's second identity and the representation formula (Colton–Kress, Inverse Acoustic and Electromagnetic Scattering Theory, Thm 2.1); used for Lemma 2.4 of C. Wu and J. Yang, arXiv:2406.06129v2.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

/-- the small-circle limit of Green's representation at the pole of the Green function -/
theorem small_circle_limit (k : ℝ) (hk : 0 < k) (h : ℝ) (O : Set R2) (hO : IsOpen O)
    (v : R2 → ℂ) (hv : ContDiffOn ℝ 2 v O) (x : R2) (hxO : x ∈ O) (hx : x 1 < h) :
    Filter.Tendsto (fun ε : ℝ => ∫ ψ in (0 : ℝ)..(2 * Real.pi),
        (v (x + pt (ε * Real.cos ψ) (ε * Real.sin ψ)) *
            fderiv ℝ (fun y => Phi k x y - Phi k x (refl h y)) (x + pt (ε * Real.cos ψ) (ε * Real.sin ψ))
              (pt (Real.cos ψ) (Real.sin ψ)) -
          (Phi k x (x + pt (ε * Real.cos ψ) (ε * Real.sin ψ)) -
              Phi k x (refl h (x + pt (ε * Real.cos ψ) (ε * Real.sin ψ)))) *
            fderiv ℝ v (x + pt (ε * Real.cos ψ) (ε * Real.sin ψ)) (pt (Real.cos ψ) (Real.sin ψ))) * ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-v x)) := by sorry

end RoughSurfaceScattering
