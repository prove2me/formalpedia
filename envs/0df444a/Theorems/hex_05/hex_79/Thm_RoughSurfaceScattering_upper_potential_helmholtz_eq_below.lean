-- Prove2me | Theorems.hex_05.hex_79.Thm_RoughSurfaceScattering_upper_potential_helmholtz_eq_below
-- name    : RoughSurfaceScattering.upper_potential_helmholtz_eq_below
-- status  : Proved
-- author  : @もち
-- created : 2026-12-03T17:05:26.802131+00:00
-- url     : https://prove2.me/theorems/057973e2-3f85-53ec-a929-f263814f4ac0
-- title:
--   The upper layer potential satisfies the Helmholtz equation below the interface
-- statement:
--   Let $f\in BC^{1,1}$, $k_+>0$, $0<\alpha<1$, $h_-<\inf f$, $\varphi\in BC^{1,\alpha}(\Gamma)$, $\psi\in BC^{0,\alpha}(\Gamma)$, and $u_+=\mathcal D^+\varphi+\mathcal S^+\psi$ with kernel $G_{k_+}^{+(I)}(\cdot,\cdot;h_-)$. Then $\Delta u_++k_+^2u_+=0$ pointwise in $D^-\cap U_{h_-}^+$.
--   *Proof.* For fixed $y\in\Gamma$, $G_{k_+}^{+(I)}(\cdot,y;h_-)$ solves the Helmholtz equation in $U_{h_-}^+\setminus\{y\}$. Differentiating twice under the integral sign, justified by (2.6) as in [42, Lemma 4.1], gives the equation for $u_+$.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Section 4 (layer potentials (4.1) with the impedance Green's function G^{+(I)}(., .; h_-) of the half plane U_{h_-}^+), properties from [42, Lemma 4.1] (Zhang & Chandler-Wilde).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

/-- Section 4 ([42, Lemma 4.1]): the upper layer potential satisfies `Δu + k₊²u = 0` in `D^- ∩ U_{h₋}^+`. -/
theorem upper_potential_helmholtz_eq_below (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp : ℝ) (hkp : 0 < kp)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hm : ℝ) (hhm : hm < finf f)
    (φ ψ : ℝ → ℂ) (hφ : IsBC1AlphaGam f α φ) (hψ : IsBC0AlphaGam f α ψ) :
    IsHelmholtzOn (Dminus f ∩ {x | hm < x 1}) kp (fun x => doubleLayer f kp hm 1 φ x + singleLayer f kp hm 1 ψ x) := by
  sorry

end RoughSurfaceScattering
