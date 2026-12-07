-- Prove2me | Theorems.hex_11.hex_da.Thm_RoughSurfaceScattering_lower_lp_dprc_rep
-- name    : RoughSurfaceScattering.lower_lp_dprc_rep
-- status  : Proved
-- author  : @もち
-- created : 2026-12-03T16:42:23.32715+00:00
-- url     : https://prove2.me/theorems/11da6e2b-3cca-5044-b110-3f7921bd195e
-- title:
--   Downward radiation representation of the scaled lower layer potential
-- statement:
--   Let $f\in BC^{1,1}$, $k_->0$, $\mu>0$, $0<\alpha<1$, $h_+>\sup f$, $\varphi\in BC^{1,\alpha}(\Gamma)$, $\psi\in BC^{0,\alpha}(\Gamma)$, and let $v=\mu^{-1}(\mathcal D^-\varphi+\mathcal S^-\psi)$ be built on $G_{k_-}^{-(I)}(\cdot,\cdot;h_+)$. Then there are $h$ and $\chi\in L^\infty(\mathbb R)$ with $U_h^-\subseteq D^-$ and $v(x)=-2\int_{\Gamma_h}\partial_{y_2}\Phi_{k_-}(x,y)\,\chi(y)\,ds(y)$ for $x\in U_h^-$, i.e. the representation of Definition 2.2 with $\theta=-1$.
--   *Proof ([42, Lemma 4.3]).* Take $h<\inf f$ and $\chi=v|_{\Gamma_h}$. $v$ is a bounded Helmholtz solution in $U_h^-$ satisfying the DPRC, because $G^{-(I)}$ does.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Section 4 (layer potentials (4.1) with kernel G^{-(I)}_{k_-}(., .; h_+), the ansatz (4.2) and the properties used in the proof of Theorem 4.2), citing [42] (Zhang & Chandler-Wilde, Lemmas 4.1-4.4).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

/-- Section 4 ([42, Lemma 4.3]): below `Γ` the scaled lower layer potential has the DPRC representation (2.4). -/
theorem lower_lp_dprc_rep (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (km μ : ℝ) (hkm : 0 < km)
    (hμ : 0 < μ) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hp : ℝ) (hhp : fsup f < hp)
    (φ ψ : ℝ → ℂ) (hφ : IsBC1AlphaGam f α φ) (hψ : IsBC0AlphaGam f α ψ) :
    ∃ (h : ℝ) (χ : ℝ → ℂ), MemLp χ ⊤ volume ∧ Uminus h ⊆ Dminus f ∧
      ∀ x ∈ Uminus h, (μ : ℂ)⁻¹ * (doubleLayer f km hp (-1) φ x + singleLayer f km hp (-1) ψ x) =
        -2 * ∫ t, dPhi_dy2 km x (pt t h) * χ t := by
  sorry

end RoughSurfaceScattering
