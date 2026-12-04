-- Prove2me | Theorems.hex_1a.hex_35.Thm_RoughSurfaceScattering_lower_lp_bounded_below
-- name    : RoughSurfaceScattering.lower_lp_bounded_below
-- status  : Open
-- author  : @もち
-- created : 2026-12-03T16:42:21.365148+00:00
-- url     : https://prove2.me/theorems/1a35e5cb-a0a2-5877-84e3-dfa228a9b3e7
-- title:
--   Boundedness of the scaled lower layer potential below the interface
-- statement:
--   Let $f\in BC^{1,1}$, $k_->0$, $\mu>0$, $0<\alpha<1$, $h_+>\sup f$, $\varphi\in BC^{1,\alpha}(\Gamma)$, $\psi\in BC^{0,\alpha}(\Gamma)$, and let $v=\mu^{-1}(\mathcal D^-\varphi+\mathcal S^-\psi)$ be built on $G_{k_-}^{-(I)}(\cdot,\cdot;h_+)$. Then $v$ is bounded on $D^-$.
--   *Proof ([42, Lemma 4.2]).* Use the decay (2.6) of the kernels and boundedness of the densities. Near $\Gamma$, use the standard bounds for layer potentials with Hölder densities.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Section 4 (layer potentials (4.1) with kernel G^{-(I)}_{k_-}(., .; h_+), the ansatz (4.2) and the properties used in the proof of Theorem 4.2), citing [42] (Zhang & Chandler-Wilde, Lemmas 4.1-4.4).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

/-- Section 4 ([42, Lemma 4.2]): the scaled lower layer potential is bounded in `D^-`. -/
theorem lower_lp_bounded_below (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (km μ : ℝ) (hkm : 0 < km)
    (hμ : 0 < μ) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hp : ℝ) (hhp : fsup f < hp)
    (φ ψ : ℝ → ℂ) (hφ : IsBC1AlphaGam f α φ) (hψ : IsBC0AlphaGam f α ψ) :
    ∃ C : ℝ, ∀ x ∈ Dminus f, ‖(μ : ℂ)⁻¹ * (doubleLayer f km hp (-1) φ x + singleLayer f km hp (-1) ψ x)‖ ≤ C := by
  sorry

end RoughSurfaceScattering
