-- Prove2me | Theorems.hex_2a.hex_05.Thm_RoughSurfaceScattering_tsp_layer_stability_lower
-- name    : RoughSurfaceScattering.tsp_layer_stability_lower
-- status  : Open
-- author  : @もち
-- created : 2026-12-03T11:13:16.34315+00:00
-- url     : https://prove2.me/theorems/2a058d3b-984d-5284-a145-a8b55ef01d25
-- title:
--   Stable TSP solution in H1 of a bounded subdomain of D- (Theorem 4.3, lower field)
-- statement:
--   Under (2.2), for $0<\alpha<1$ and a bounded open $D_0\subseteq D^-$ there is $C$ such that for all data $(d_1,d_2)\in BC^{1,\alpha}(\Gamma)\times BC^{0,\alpha}(\Gamma)$ the TSP has a solution $(u_+,u_-)$ with
--   $$\|u_-\|_{H^1(D_0)}\le C\big(\|d_1\|_{1,\alpha,\Gamma}+\|d_2\|_{0,\alpha,\Gamma}\big).$$
--   *Proof (paper).* Take the layer-potential solution (4.2) with $(\varphi,\psi)=M^{-1}(d_1,d_2)$ (Theorem 4.3). $M^{-1}$ is bounded, and the potentials with BC$^{1,\alpha}\times$BC$^{0,\alpha}$ densities are $BC^1$ up to $\Gamma$ on bounded sets (Lemma 4.1, [42, Lemma 4.4]), so their $H^1(D_0)$ norm is controlled.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Theorem 4.3 and Lemma 4.1 (layer-potential solution (4.1)-(4.3) with M boundedly invertible on BC^{1,α}×BC^{0,α}, [42, Section 4.3]); kernel bounds (2.6).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

/-- Theorem 4.3 with Lemma 4.1 (stability of the layer-potential solution, lower field): for a
bounded open `D₀ ⊆ D⁻`, the TSP has a solution whose lower field is bounded in `H¹(D₀)` by the
Hölder norms of the data. -/
theorem tsp_layer_stability_lower (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp km μ : ℝ)
    (hpar : ParamCond kp km μ) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (D0 : Set R2)
    (hD0 : IsOpen D0) (hb : Bornology.IsBounded D0) (hsub : D0 ⊆ Dminus f) :
    ∃ C : ℝ, ∀ (d1 d2 : ℝ → ℂ), IsBC1AlphaGam f α d1 → IsBC0AlphaGam f α d2 →
      ∃ up um : R2 → ℂ, IsTSPSolution f kp km μ d1 d2 up um ∧
      h1Norm D0 um ≤ ENNReal.ofReal (C * (holderNorm1 f α d1 + holderNorm0 f α d2)) := by
  sorry

end RoughSurfaceScattering
