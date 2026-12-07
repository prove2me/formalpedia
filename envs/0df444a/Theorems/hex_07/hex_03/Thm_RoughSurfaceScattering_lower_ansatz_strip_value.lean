-- Prove2me | Theorems.hex_07.hex_03.Thm_RoughSurfaceScattering_lower_ansatz_strip_value
-- name    : RoughSurfaceScattering.lower_ansatz_strip_value
-- status  : Proved
-- author  : @もち
-- created : 2026-12-04T00:25:58.548039+00:00
-- url     : https://prove2.me/theorems/07031ffc-0306-5739-ae5c-781f3b002c7e
-- title:
--   Continuity and boundedness of the lower ansatz on the closed strip
-- statement:
--   Let $f\in BC^{1,1}$, $k_->0$, $\mu>0$, $h_+>\sup f$, $\varphi\in BC^{1,\alpha}(\Gamma)$, $\psi\in BC^{0,\alpha}(\Gamma)$, and $h<\inf f$. Let $\mathcal D,\mathcal S$ use $G_{k_-}^{-(I)}(\cdot,\cdot;h_+)$. Set $u=\mu^{-1}(\mathcal D\varphi+\mathcal S\psi)$ in $D^-$, and $u=\mu^{-1}(\mathcal D\varphi+\mathcal S\psi-\frac12\varphi)$ on $\Gamma$, where on $\Gamma$ the layers are given by their direct values. Then $u$ is continuous and bounded on $\overline{D^-}\setminus U_h^-$.
--   *Proof sketch.*
--   1. The jump relation $\lim_{D^-}\mathcal D\varphi=\mathcal D\varphi|_\Gamma-\frac12\varphi$ and the continuity of $\mathcal S\psi$ give continuity up to $\Gamma$.
--   2. Boundedness follows from the uniform decay $|G|,|\nabla G|\le C(1+|x_1-y_1|)^{-3/2}$ for $x_2\ge h$ and uniform local estimates near $\Gamma$ (Colton–Kress Thm 3.1).
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Section 4 (the lower ansatz u_- = mu^{-1}(D+S) in D^- belongs to BC^1 of the strip, by [42, Lemma 4.1] / [DTS03]); D. Colton and R. Kress, Inverse Acoustic and Electromagnetic Scattering Theory, Thms. 3.1-3.3 (layer potentials with Hölder densities are C^1 up to the boundary).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

theorem lower_ansatz_strip_value (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (km μ : ℝ) (hkm : 0 < km)
    (hμ : 0 < μ) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hp : ℝ) (hhp : fsup f < hp)
    (φ ψ : ℝ → ℂ) (hφ : IsBC1AlphaGam f α φ) (hψ : IsBC0AlphaGam f α ψ) (h : ℝ) (hh : h < finf f) :
    ContinuousOn (fun x => (μ : ℂ)⁻¹ * (doubleLayer f km hp (-1) φ x +
        singleLayer f km hp (-1) ψ x + (if x 1 < f (x 0) then 0 else -(φ (x 0) / 2)))) (stripMinus f h) ∧
      ∃ C : ℝ, ∀ x ∈ stripMinus f h, ‖(μ : ℂ)⁻¹ * (doubleLayer f km hp (-1) φ x +
        singleLayer f km hp (-1) ψ x + (if x 1 < f (x 0) then 0 else -(φ (x 0) / 2)))‖ ≤ C := by
  sorry

end RoughSurfaceScattering
