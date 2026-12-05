-- Prove2me | Theorems.hex_42.hex_4c.Thm_RoughSurfaceScattering_layer_potential_fderiv_le
-- name    : RoughSurfaceScattering.layer_potential_fderiv_le
-- status  : Proved
-- author  : @もち
-- created : 2026-12-03T14:04:29.986088+00:00
-- url     : https://prove2.me/theorems/424c3e29-8287-5113-b391-78ae9fcc0327
-- title:
--   Derivative of the layer potentials by differentiation under the integral
-- statement:
--   Let $f\in BC^{1,1}$, $k>0$, $0<\alpha<1$, $a<\inf f$, $\varphi\in BC^{1,\alpha}(\Gamma)$, $\psi\in BC^{0,\alpha}(\Gamma)$ and $x\in D^+$. With $G=G_k^{+(I)}(\cdot,\cdot;a)$,
--   $$\big\|\nabla(\mathcal D\varphi+\mathcal S\psi)(x)\big\|\le\int_\Gamma\Big(\big|\nabla_x\partial_{n'(y)}G(x,y)\big|\,|\varphi(y)|+\big|\nabla_xG(x,y)\big|\,|\psi(y)|\Big)\,ds(y).$$
--   *Proof.* For $x$ at positive distance from $\Gamma$ the kernels are smooth in $x$, and by (2.6) their $x$-derivatives are dominated, locally uniformly in $x$, by an integrable function of $y\in\Gamma$; so the derivative is the integral of the kernel derivatives, and the norm bound follows.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Section 4 (layer potentials (4.1)) with kernel bounds (2.6); differentiation under the integral sign by dominated convergence.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

/-- Differentiation under the integral sign for the layer potentials in `D^+` (justified by the
kernel bounds (2.6)): for `x ∈ D^+`, the derivative of `𝒟φ + 𝒮ψ` is the integral of the
`x`-derivatives of the kernels, hence
`‖∇(𝒟φ + 𝒮ψ)(x)‖ ≤ ∫_Γ (|∇ₓ ∂G/∂n'(y)| |φ| + |∇ₓ G| |ψ|) ds(y)`. -/
theorem layer_potential_fderiv_le (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (a : ℝ) (ha : a < finf f)
    (φ ψ : ℝ → ℂ) (hφ : IsBC1AlphaGam f α φ) (hψ : IsBC0AlphaGam f α ψ) (x : R2)
    (hx : x ∈ Dplus f) :
    ‖fderiv ℝ (fun y => doubleLayer f k a 1 φ y + singleLayer f k a 1 ψ y) x‖ ≤
      ∫ t, (‖fderiv ℝ (fun z => fderiv ℝ (fun y => Gimp k a 1 z y) (gpt f t) (normalUp f t)) x‖ *
          ‖φ t‖ + ‖fderiv ℝ (fun z => Gimp k a 1 z (gpt f t)) x‖ * ‖ψ t‖) * arcDen f t := by
  sorry

end RoughSurfaceScattering
