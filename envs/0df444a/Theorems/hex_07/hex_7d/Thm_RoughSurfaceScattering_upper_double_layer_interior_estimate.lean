-- Prove2me | Theorems.hex_07.hex_7d.Thm_RoughSurfaceScattering_upper_double_layer_interior_estimate
-- name    : RoughSurfaceScattering.upper_double_layer_interior_estimate
-- status  : Proved
-- author  : @もち
-- created : 2026-12-04T08:27:58.025483+00:00
-- url     : https://prove2.me/theorems/077d9552-3266-5d71-9a93-a05aa4f77321
-- title:
--   Linear bound for the upper double-layer potential on bounded subdomains
-- statement:
--   Let $\Gamma=\{(s,f(s))\}$ with $f\in BC^{1,1}$, $k>0$, $0<\alpha<1$, $a<\inf f$, and $G=G^{+(I)}_k(\cdot,\cdot;a)$. Let $D_0\subseteq D^+$ be open and bounded. Then there is $C$ such that for all $\varphi\in BC^{1,\alpha}(\Gamma)$ and $x\in D_0$,
--   $$|\mathcal D\varphi(x)|,\ |\nabla\mathcal D\varphi(x)|\le C\|\varphi\|_{1,\alpha,\Gamma}.$$
--
--   *Proof sketch.*
--   - Localise with a cutoff around the bounded piece of $\Gamma$ near $\overline{D_0}$.
--   - On that piece, Colton–Kress Thm 2.23 gives boundedness of $\mathcal D_0:C^{1,\alpha}\to C^{1,\alpha}(\overline{D^+})$, where $\mathcal D_0$ has kernel $\Phi_k$.
--   - The remaining kernel ($R=G-\Phi_k$ near $\Gamma$, and the far part of $G$) is smooth on $\overline{D_0}\times\Gamma$ and decays like $(1+|x_1-y_1|)^{-3/2}$, so it contributes at most $C\|\varphi\|_\infty$.
-- source:
--   D. Colton and R. Kress, Integral Equation Methods in Scattering Theory (Wiley 1983), Thms 2.12, 2.17, 2.23 (boundedness of layer potentials from Hölder spaces up to the boundary); S. N. Chandler-Wilde, C. R. Ross and B. Zhang, Proc. R. Soc. Lond. A 455 (1999), Sec. 3; C. Wu and J. Yang, arXiv:2406.06129v2, Sec. 4.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

theorem upper_double_layer_interior_estimate (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ)
    (hk : 0 < k) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (a : ℝ) (ha : ∀ t, a < f t) :
    a < finf f →
    ∀ D0 : Set R2, IsOpen D0 → Bornology.IsBounded D0 → D0 ⊆ Dplus f →
      ∃ C : ℝ, ∀ φ : ℝ → ℂ, IsBC1AlphaGam f α φ → ∀ x ∈ D0,
        ‖doubleLayer f k a 1 φ x‖ ≤ C * holderNorm1 f α φ ∧
        ‖fderiv ℝ (fun y => doubleLayer f k a 1 φ y) x‖ ≤ C * holderNorm1 f α φ := by
  sorry

end RoughSurfaceScattering
