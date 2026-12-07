-- Prove2me | Theorems.hex_2d.hex_53.Thm_RoughSurfaceScattering_lower_ansatz_strip_bc1
-- name    : RoughSurfaceScattering.lower_ansatz_strip_bc1
-- status  : Proved
-- author  : @もち
-- created : 2026-12-03T16:42:33.867275+00:00
-- url     : https://prove2.me/theorems/2d533e19-62d0-5ac6-9f0d-4d68a0f279c6
-- title:
--   BC^1 regularity of the scaled lower ansatz on a strip below the interface
-- statement:
--   Let $f\in BC^{1,1}$, $k_->0$, $\mu>0$, $0<\alpha<1$, $h_+>\sup f$, $\varphi\in BC^{1,\alpha}(\Gamma)$, $\psi\in BC^{0,\alpha}(\Gamma)$, and let $v=\mu^{-1}(\mathcal D^-\varphi+\mathcal S^-\psi)$ be built on $G_{k_-}^{-(I)}(\cdot,\cdot;h_+)$. Let $w=v$ in $D^-$ and $w=\mu^{-1}(\mathcal D^-\varphi+\mathcal S^-\psi-\varphi/2)$ on $\Gamma$, the boundary value from the jump relation. Then there are $h<\inf f$ and a map $Dw$ such that $w$ is $BC^1$ on the closed strip $\overline{D^-}\setminus U_h^-$.
--   *Proof ([42, Lemmas 4.1, 4.4]).* The layer potentials with Hölder densities extend $C^1$ up to $\Gamma$ with bounded derivatives, and their boundary values are given by the jump relations.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Section 4 (layer potentials (4.1) with kernel G^{-(I)}_{k_-}(., .; h_+), the ansatz (4.2) and the properties used in the proof of Theorem 4.2), citing [42] (Zhang & Chandler-Wilde, Lemmas 4.1-4.4).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

/-- Section 4 ([42, Lemmas 4.1, 4.4]): the scaled lower ansatz, extended to `Γ` by the jump relation, is `BC¹` on a closed strip below `Γ`. -/
theorem lower_ansatz_strip_bc1 (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (km μ : ℝ) (hkm : 0 < km)
    (hμ : 0 < μ) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hp : ℝ) (hhp : fsup f < hp)
    (φ ψ : ℝ → ℂ) (hφ : IsBC1AlphaGam f α φ) (hψ : IsBC0AlphaGam f α ψ) :
    ∃ h : ℝ, h < finf f ∧ ∃ Dum : R2 → (R2 →L[ℝ] ℂ),
      IsBC1On (stripMinus f h) (fun x => (μ : ℂ)⁻¹ * (doubleLayer f km hp (-1) φ x +
        singleLayer f km hp (-1) ψ x + (if x 1 < f (x 0) then 0 else -(φ (x 0) / 2)))) Dum := by
  sorry

end RoughSurfaceScattering
