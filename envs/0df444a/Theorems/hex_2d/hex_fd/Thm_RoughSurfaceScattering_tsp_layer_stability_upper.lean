-- Prove2me | Theorems.hex_2d.hex_fd.Thm_RoughSurfaceScattering_tsp_layer_stability_upper
-- name    : RoughSurfaceScattering.tsp_layer_stability_upper
-- status  : Open
-- author  : @もち
-- created : 2026-12-03T11:13:14.819667+00:00
-- url     : https://prove2.me/theorems/2dfdc2ec-06a4-5c60-b723-7f63035055d1
-- title:
--   Stable TSP solution near a point of D+ (Theorem 4.3, upper field)
-- statement:
--   Under (2.2), for $0<\alpha<1$ and $x_0\in D^+$ there are $r>0$ with $\bar B_r(x_0)\subseteq D^+$ and $C$ such that for all data $(d_1,d_2)\in BC^{1,\alpha}(\Gamma)\times BC^{0,\alpha}(\Gamma)$ the TSP has a solution $(u_+,u_-)$ with
--   $$|u_+(x)|,\ |\nabla u_+(x)|\le C\big(\|d_1\|_{1,\alpha,\Gamma}+\|d_2\|_{0,\alpha,\Gamma}\big),\qquad |x-x_0|\le r .$$
--   *Proof (paper).* Take the layer-potential solution (4.1) with $(\varphi,\psi)=M^{-1}(d_1,d_2)$ (Theorem 4.3). $M^{-1}$ is bounded on $BC^{1,\alpha}\times BC^{0,\alpha}$, and the kernels $G^{+(I)}$, $\partial G^{+(I)}/\partial n$ and their $x$-gradients are uniformly integrable for $x$ in a ball at positive distance from $\Gamma$ (bounds (2.6)).
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Theorem 4.3 and Lemma 4.1 (layer-potential solution (4.1)-(4.3) with M boundedly invertible on BC^{1,α}×BC^{0,α}, [42, Section 4.3]); kernel bounds (2.6).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

/-- Theorem 4.3 with Lemma 4.1 (stability of the layer-potential solution, upper field): near a
point of `D⁺`, the TSP has a solution whose upper field and gradient are bounded by the Hölder
norms of the data. -/
theorem tsp_layer_stability_upper (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp km μ : ℝ)
    (hpar : ParamCond kp km μ) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (x0 : R2) (hx0 : x0 ∈ Dplus f) :
    ∃ r > (0 : ℝ), Metric.closedBall x0 r ⊆ Dplus f ∧ ∃ C : ℝ,
    ∀ (d1 d2 : ℝ → ℂ), IsBC1AlphaGam f α d1 → IsBC0AlphaGam f α d2 →
      ∃ up um : R2 → ℂ, IsTSPSolution f kp km μ d1 d2 up um ∧
      ∀ x ∈ Metric.closedBall x0 r,
        ‖up x‖ ≤ C * (holderNorm1 f α d1 + holderNorm0 f α d2) ∧
        ‖fderiv ℝ up x‖ ≤ C * (holderNorm1 f α d1 + holderNorm0 f α d2) := by
  sorry

end RoughSurfaceScattering
