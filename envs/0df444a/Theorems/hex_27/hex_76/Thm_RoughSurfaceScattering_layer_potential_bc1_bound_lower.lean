-- Prove2me | Theorems.hex_27.hex_76.Thm_RoughSurfaceScattering_layer_potential_bc1_bound_lower
-- name    : RoughSurfaceScattering.layer_potential_bc1_bound_lower
-- status  : Proved
-- author  : @もち
-- created : 2026-12-03T14:08:39.465492+00:00
-- url     : https://prove2.me/theorems/2776004f-f1f0-5c4d-b64b-9bbc81379b3c
-- title:
--   Lower layer potentials are BC^1 on bounded subsets of D-
-- statement:
--   Let $f\in BC^{1,1}$ with $\Gamma=\{(t,f(t))\}$, $k>0$, $\mu>0$, $0<\alpha<1$, $h_+>\sup f$, and let $\mathcal D^-$, $\mathcal S^-$ be the double- and single-layer potentials (4.1) with the impedance half-plane Green's function $G_k^{-(I)}(\cdot,\cdot;h_+)$. Let $D_0\subseteq D^-$ be open and bounded. There is $C$ such that for all $\varphi\in BC^{1,\alpha}(\Gamma)$, $\psi\in BC^{0,\alpha}(\Gamma)$ and $x\in D_0$, the function $u=\mu^{-1}(\mathcal D^-\varphi+\mathcal S^-\psi)$ satisfies
--   $$|u(x)|\le C\big(\|\varphi\|_{1,\alpha}+\|\psi\|_{0,\alpha}\big),\qquad \|\nabla u(x)\|\le C\big(\|\varphi\|_{1,\alpha}+\|\psi\|_{0,\alpha}\big).$$
--   *Proof (paper).* By [42, Lemma 4.4], $\mathcal D^-$ maps $BC^{1,\alpha}(\Gamma)$ and $\mathcal S^-$ maps $BC^{0,\alpha}(\Gamma)$ boundedly into $BC^{1}$ of bounded subsets of $D^-$, up to $\Gamma$; this is Lemma 4.1 of the paper.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Lemma 4.1 (quoting [42, Lemma 4.4], Zhang & Chandler-Wilde): mapping properties of the layer potentials (4.1) into BC^1 of bounded subdomains.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

/-- Lemma 4.1 ([42, Lemma 4.4]): the lower layer potential `μ⁻¹(𝒟⁻φ + 𝒮⁻ψ)` (wavenumber `k > 0`,
reflection height `h₊ > sup f`) with densities `φ ∈ BC^{1,α}(Γ)`, `ψ ∈ BC^{0,α}(Γ)` is `BC¹` up to
`Γ` on bounded subsets of `D^-`, with value and gradient bounded by `C(‖φ‖_{1,α} + ‖ψ‖_{0,α})`. -/
theorem layer_potential_bc1_bound_lower (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k μ : ℝ) (hk : 0 < k)
    (hμ : 0 < μ) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hp : ℝ) (hhp : fsup f < hp)
    (D0 : Set R2) (hD0 : IsOpen D0) (hb : Bornology.IsBounded D0) (hsub : D0 ⊆ Dminus f) :
    ∃ C : ℝ, ∀ φ ψ : ℝ → ℂ, IsBC1AlphaGam f α φ → IsBC0AlphaGam f α ψ → ∀ x ∈ D0,
      ‖(μ : ℂ)⁻¹ * (doubleLayer f k hp (-1) φ x + singleLayer f k hp (-1) ψ x)‖ ≤
        C * (holderNorm1 f α φ + holderNorm0 f α ψ) ∧
      ‖fderiv ℝ (fun y => (μ : ℂ)⁻¹ * (doubleLayer f k hp (-1) φ y + singleLayer f k hp (-1) ψ y))
          x‖ ≤ C * (holderNorm1 f α φ + holderNorm0 f α ψ) := by
  sorry

end RoughSurfaceScattering
