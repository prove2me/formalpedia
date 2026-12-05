-- Prove2me | Theorems.hex_22.hex_ff.Thm_RoughSurfaceScattering_lower_lp_helmholtz_below
-- name    : RoughSurfaceScattering.lower_lp_helmholtz_below
-- status  : Proved
-- author  : @もち
-- created : 2026-12-03T16:42:18.279343+00:00
-- url     : https://prove2.me/theorems/22ff3c43-e9f9-55ff-816d-7db1e9c99d5c
-- title:
--   The scaled lower layer potential solves the Helmholtz equation below the interface
-- statement:
--   Let $f\in BC^{1,1}$, $k_->0$, $\mu>0$, $0<\alpha<1$, $h_+>\sup f$, $\varphi\in BC^{1,\alpha}(\Gamma)$, $\psi\in BC^{0,\alpha}(\Gamma)$, and let $v=\mu^{-1}(\mathcal D^-\varphi+\mathcal S^-\psi)$ be built on $G_{k_-}^{-(I)}(\cdot,\cdot;h_+)$. Then $v\in C^2(D^-)$ and $\Delta v+k_-^2v=0$ in $D^-$.
--   *Proof ([42, Lemma 4.1]).* The kernels are smooth Helmholtz solutions away from $\Gamma$, with derivatives up to order two dominated by an integrable function by (2.6), so one may differentiate under the integral sign.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Section 4 (layer potentials (4.1) with kernel G^{-(I)}_{k_-}(., .; h_+), the ansatz (4.2) and the properties used in the proof of Theorem 4.2), citing [42] (Zhang & Chandler-Wilde, Lemmas 4.1-4.4).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

/-- Section 4 ([42, Lemma 4.1]): the scaled lower layer potential is `C²` and solves the Helmholtz equation in `D^-`. -/
theorem lower_lp_helmholtz_below (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (km μ : ℝ) (hkm : 0 < km)
    (hμ : 0 < μ) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hp : ℝ) (hhp : fsup f < hp)
    (φ ψ : ℝ → ℂ) (hφ : IsBC1AlphaGam f α φ) (hψ : IsBC0AlphaGam f α ψ) :
    ContDiffOn ℝ 2 (fun x => (μ : ℂ)⁻¹ * (doubleLayer f km hp (-1) φ x + singleLayer f km hp (-1) ψ x)) (Dminus f) ∧ IsHelmholtzOn (Dminus f) km (fun x => (μ : ℂ)⁻¹ * (doubleLayer f km hp (-1) φ x + singleLayer f km hp (-1) ψ x)) := by
  sorry

end RoughSurfaceScattering
