-- Prove2me | Theorems.hex_20.hex_6c.Thm_RoughSurfaceScattering_layer_potential_local_bound
-- name    : RoughSurfaceScattering.layer_potential_local_bound
-- status  : Proved
-- author  : @もち
-- created : 2026-12-03T13:43:29.400205+00:00
-- url     : https://prove2.me/theorems/206cf43a-068f-5e7e-9100-3211c760a482
-- title:
--   Local bound for the layer potentials away from Γ (kernel bounds (2.6))
-- statement:
--   Let $f\in BC^{1,1}$, $k>0$, $0<\alpha<1$, $h_-<\inf f$ and $x_0\in D^+$. There are $r>0$ with $\bar B_r(x_0)\subseteq D^+$ and $C$ such that for all densities $\varphi\in BC^{1,\alpha}(\Gamma)$, $\psi\in BC^{0,\alpha}(\Gamma)$ and $|x-x_0|\le r$,
--   $$|(\mathcal D^+\varphi+\mathcal S^+\psi)(x)|,\ |\nabla(\mathcal D^+\varphi+\mathcal S^+\psi)(x)|\le C\big(\|\varphi\|_\infty+\|\psi\|_\infty\big),$$
--   where $\mathcal D^+,\mathcal S^+$ are the double/single-layer potentials with the impedance Green's function $G_k^{+(I)}(\cdot,\cdot;h_-)$.
--   *Proof (paper).* For $x$ at positive distance from $\Gamma$, the kernels $G^{+(I)}$, $\partial G^{+(I)}/\partial n(y)$ and their $x$-gradients are bounded by $C(1+|x_1-y_1|)^{-3/2}$ (bounds (2.6)), which is integrable along $\Gamma$; differentiation under the integral is justified by the same bound.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, kernel bounds (2.6) for the impedance half-plane Green's function G^{±(I)} (from [42], Zhang & Chandler-Wilde).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

/-- Kernel bounds (2.6) for the impedance Green's function: for `x₀ ∈ D^+` there is a closed ball
around `x₀` inside `D^+` on which the layer potentials `𝒟⁺φ + 𝒮⁺ψ` (wavenumber `k > 0`, reflection
height `h₋ < inf f`) and their gradients are bounded by `C (‖φ‖_∞ + ‖ψ‖_∞)`, uniformly in the
densities `φ ∈ BC^{1,α}(Γ)`, `ψ ∈ BC^{0,α}(Γ)`. -/
theorem layer_potential_local_bound (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hm : ℝ) (hhm : hm < finf f)
    (x0 : R2) (hx0 : x0 ∈ Dplus f) :
    ∃ r > (0 : ℝ), Metric.closedBall x0 r ⊆ Dplus f ∧ ∃ C : ℝ,
      ∀ φ ψ : ℝ → ℂ, IsBC1AlphaGam f α φ → IsBC0AlphaGam f α ψ →
      ∀ x ∈ Metric.closedBall x0 r,
        ‖doubleLayer f k hm 1 φ x + singleLayer f k hm 1 ψ x‖ ≤
          C * (supNormGam φ + supNormGam ψ) ∧
        ‖fderiv ℝ (fun y => doubleLayer f k hm 1 φ y + singleLayer f k hm 1 ψ y) x‖ ≤
          C * (supNormGam φ + supNormGam ψ) := by
  sorry

end RoughSurfaceScattering
