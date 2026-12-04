-- Prove2me | Theorems.hex_1b.hex_98.Thm_RoughSurfaceScattering_upper_lp_bounded_above
-- name    : RoughSurfaceScattering.upper_lp_bounded_above
-- status  : Open
-- author  : @もち
-- created : 2026-12-03T16:35:14.368901+00:00
-- url     : https://prove2.me/theorems/1b98e1fd-eda8-5d50-bb8b-957855e25f06
-- title:
--   Boundedness of the upper layer potential above the interface
-- statement:
--   Let $f\in BC^{1,1}$, $k_+>0$, $0<\alpha<1$, $h_-<\inf f$, $\varphi\in BC^{1,\alpha}(\Gamma)$, $\psi\in BC^{0,\alpha}(\Gamma)$, and let $u=\mathcal D^+\varphi+\mathcal S^+\psi$ be built on $G_{k_+}^{+(I)}(\cdot,\cdot;h_-)$. Then $u$ is bounded on $D^+$.
--   *Proof ([42, Lemma 4.2]).* Away from $\Gamma$ this follows from the decay (2.6), $|G|,|\nabla G|\le C(1+|x_1-y_1|)^{-3/2}$, together with boundedness of the densities. Near $\Gamma$ one uses the standard boundedness of layer potentials with Hölder densities on $BC^{1,1}$ curves.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Section 4 (layer potentials (4.1) with kernel G^{+(I)}_{k_+}(., .; h_-), the ansatz (4.2) and the properties used in the proof of Theorem 4.2), citing [42] (Zhang & Chandler-Wilde, Lemmas 4.1-4.4).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

/-- Section 4 ([42, Lemma 4.2]): the upper layer potential is bounded in `D^+`. -/
theorem upper_lp_bounded_above (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp : ℝ) (hkp : 0 < kp)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hm : ℝ) (hhm : hm < finf f) (φ ψ : ℝ → ℂ)
    (hφ : IsBC1AlphaGam f α φ) (hψ : IsBC0AlphaGam f α ψ) :
    ∃ C : ℝ, ∀ x ∈ Dplus f, ‖doubleLayer f kp hm 1 φ x + singleLayer f kp hm 1 ψ x‖ ≤ C := by
  sorry

end RoughSurfaceScattering
