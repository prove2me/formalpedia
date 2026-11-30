-- Prove2me | Theorems.hex_11.hex_f0.Thm_RoughSurfaceScattering_halfdisc_green_identity
-- name    : RoughSurfaceScattering.halfdisc_green_identity
-- status  : Proved
-- author  : @もち
-- created : 2026-11-27T14:17:44.238277+00:00
-- url     : https://prove2.me/theorems/11f000e9-c55c-5c8f-95e3-9fba3d2a07f8
-- title:
--   Green's representation on a lower half-disc with the half-plane Dirichlet Green function
-- statement:
--   Let $v\in C^2$ solve $\Delta v+k^2v=0$ in $\{x_2<z_2\}$, with $h<z_2$, and let $x\in U_h^-$. Let $D_R=\{y:|y-(0,h)|<R,\ y_2<h\}$ with $|x-(0,h)|<R$, and $G(x,y)=\Phi_k(x,y)-\Phi_k(x,y')$, where $y'=(y_1,2h-y_2)$. Then
--   $$v(x)=-2\int_{-R}^{R}\partial_{y_2}\Phi_k(x,(t,h))\,v(t,h)\,dt+\int_{-\pi}^{0}\big(G\,\partial_rv-v\,\partial_rG\big)(y(\varphi))\,R\,d\varphi,$$
--   where $y(\varphi)=(R\cos\varphi,h+R\sin\varphi)$ and $\partial_r$ is the derivative in the direction $(\cos\varphi,\sin\varphi)$.
--   *Proof idea.* Apply Green's second identity on $D_R$ minus a small disc around $x$. Use $(\Delta+k^2)G=0$ there, and $G=0$, $\partial_\nu G=2\partial_{y_2}\Phi_k$ on $\Gamma_h$. The small circle contributes $v(x)$ in the limit, because $\Phi_k\sim\frac1{2\pi}\log\frac1r$.
-- source:
--   C. Wu and J. Yang, arXiv:2406.06129v2, Lemma 2.4 ([22]); classical Green representation for radiating solutions (Colton–Kress, Inverse Acoustic and Electromagnetic Scattering Theory, Thm 2.4/2.5).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

theorem halfdisc_green_identity (k : ℝ) (hk : 0 < k) (h : ℝ) (z : R2) (hz : h < z 1)
    (v : R2 → ℂ) (hv : ContDiffOn ℝ 2 v {x | x 1 < z 1})
    (hH : IsHelmholtzOn {x | x 1 < z 1} k v) :
    ∀ x ∈ Uminus h, ∀ R : ℝ, ‖x - pt 0 h‖ < R →
      v x = -2 * (∫ t in (-R)..R, dPhi_dy2 k x (pt t h) * v (pt t h)) +
        ∫ φ in (-Real.pi)..0,
          ((Phi k x (pt (R * Real.cos φ) (h + R * Real.sin φ)) -
              Phi k x (refl h (pt (R * Real.cos φ) (h + R * Real.sin φ)))) *
            fderiv ℝ v (pt (R * Real.cos φ) (h + R * Real.sin φ)) (pt (Real.cos φ) (Real.sin φ)) -
          v (pt (R * Real.cos φ) (h + R * Real.sin φ)) *
            fderiv ℝ (fun y => Phi k x y - Phi k x (refl h y))
              (pt (R * Real.cos φ) (h + R * Real.sin φ)) (pt (Real.cos φ) (Real.sin φ))) * R := by sorry

end RoughSurfaceScattering
