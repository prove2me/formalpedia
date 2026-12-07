-- Prove2me | Theorems.hex_0d.hex_f6.Thm_RoughSurfaceScattering_upper_lp_interior_estimates
-- name    : RoughSurfaceScattering.upper_lp_interior_estimates
-- status  : Proved
-- author  : @もち
-- created : 2026-12-04T08:09:19.265492+00:00
-- url     : https://prove2.me/theorems/0df6610d-2816-56bc-a38f-c79a03a065d3
-- title:
--   Interior bounds for the upper layer potentials on bounded subdomains
-- statement:
--   Throughout, $\Gamma=\{(s,f(s))\}$ with $f\in BC^{1,1}$, $k>0$, $0<\alpha<1$, and $a<f$. $\mathcal D\varphi$ and $\mathcal S\psi$ are the double- and single-layer potentials on $\Gamma$ with kernel $G=G^{+(I)}_k(\cdot,\cdot;a)$ (`doubleLayer`/`singleLayer` with $\sigma=1$), $\varphi\in BC^{1,\alpha}(\Gamma)$, and $\psi\in BC^{0,\alpha}(\Gamma)$. Assume $a<\inf f$, and let $D_0\subseteq D^+$ be open and bounded. Then there is $C$ such that
--   - $|\mathcal D\varphi|,|\nabla\mathcal D\varphi|\le C\|\varphi\|_{1,\alpha}$ on $D_0$, and
--   - $|\mathcal S\psi|,|\nabla\mathcal S\psi|\le C\|\psi\|_{0,\alpha}$ on $D_0$.
--
--   This is the second block of `upper_layer_potential_jump_regularity`.
--
--   *Proof sketch.*
--   - Uniform boundedness of the layer operators $BC^{1,\alpha}\to BC^{1,\alpha}(\overline{D^+}\cap\{x_2\le h\})$ (Colton–Kress 2.17, 2.23, extended to rough surfaces by Chandler-Wilde–Ross–Zhang) gives these bounds up to $\Gamma$, hence on bounded $D_0$.
--   - The constants depend only on $f$, $k$, $a$, $\alpha$ and $D_0$, by linearity and the kernel bounds.
-- source:
--   S. N. Chandler-Wilde, C. R. Ross and B. Zhang, Scattering by infinite one-dimensional rough surfaces, Proc. R. Soc. Lond. A 455 (1999), Sec. 3 (layer potentials with the impedance half-plane Green's function, Thms 3.1-3.4); D. Colton and R. Kress, Integral Equation Methods in Scattering Theory, Thms 2.12, 2.13, 2.19, 2.21, 2.23; C. Wu and J. Yang, arXiv:2406.06129v2, Sec. 4.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

theorem upper_lp_interior_estimates (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (a : ℝ) (ha : ∀ t, a < f t) :
    a < finf f →
    (∀ D0 : Set R2, IsOpen D0 → Bornology.IsBounded D0 → D0 ⊆ Dplus f →
      ∃ C : ℝ,
        (∀ φ : ℝ → ℂ, IsBC1AlphaGam f α φ → ∀ x ∈ D0,
          ‖doubleLayer f k a 1 φ x‖ ≤ C * holderNorm1 f α φ ∧
          ‖fderiv ℝ (fun y => doubleLayer f k a 1 φ y) x‖ ≤ C * holderNorm1 f α φ) ∧
        (∀ ψ : ℝ → ℂ, IsBC0AlphaGam f α ψ → ∀ x ∈ D0,
          ‖singleLayer f k a 1 ψ x‖ ≤ C * holderNorm0 f α ψ ∧
          ‖fderiv ℝ (fun y => singleLayer f k a 1 ψ y) x‖ ≤ C * holderNorm0 f α ψ)) := by
  sorry

end RoughSurfaceScattering
