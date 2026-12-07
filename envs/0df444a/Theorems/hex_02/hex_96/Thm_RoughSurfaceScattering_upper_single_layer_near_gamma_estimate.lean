-- Prove2me | Theorems.hex_02.hex_96.Thm_RoughSurfaceScattering_upper_single_layer_near_gamma_estimate
-- name    : RoughSurfaceScattering.upper_single_layer_near_gamma_estimate
-- status  : Proved
-- author  : @もち
-- created : 2026-12-04T11:47:09.514833+00:00
-- url     : https://prove2.me/theorems/02967a8f-7e04-5464-ac58-c0da9c4aab8e
-- title:
--   Hölder bound for the upper single-layer potential near the interface
-- statement:
--   Let $\Gamma=\{(s,f(s))\}$ with $f\in BC^{1,1}$, $k>0$, $0<\alpha<1$, $a<\inf f$, and let $\mathcal S$ be the single-layer potential with kernel $G^{+(I)}_k(\cdot,\cdot;a)$. Let $D_0\subseteq D^+$ be open and bounded. Then there are $\eta>0$ and $C$ such that for all $\psi\in BC^{0,\alpha}(\Gamma)$ and all $x\in D_0$ with $\operatorname{dist}(x,\Gamma)<\eta$:
--   $$|\mathcal S\psi(x)|,\ |\nabla\mathcal S\psi(x)|\le C\|\psi\|_{0,\alpha,\Gamma}.$$
--
--   This is the near-boundary half of `upper_single_layer_interior_estimate`. The other half, points at distance $\ge\eta$ from $\Gamma$, is proved in the parent's assembly from the kernel decay `Gimp_offdiag_decay` by dominated differentiation.
--
--   *Proof sketch.*
--   1. Fix a cutoff $\chi$ equal to $1$ on the $2\eta$-neighbourhood of the projection of $\overline{D_0}$. Split $\psi=\chi\psi+(1-\chi)\psi$.
--   2. The far part $(1-\chi)\psi$ is controlled by $\|\psi\|_\infty$ through the kernel decay.
--   3. For $\chi\psi$, write $G=\Phi_k+R$, where $R$ is smooth near the compact piece of $\Gamma$, since its singularities lie at the reflected points below $x_2=a$.
--   4. Then apply Colton–Kress Thms 2.12 and 2.17. These give $\mathcal S_0:C^{0,\alpha}\to C^{1,\alpha}(\overline{D^+})$ bounded on compact $C^2$ boundary pieces; extend $f$'s graph piece to a closed $C^2$ curve if needed.
-- source:
--   D. Colton and R. Kress, Integral Equation Methods in Scattering Theory (Wiley 1983), Thms 2.12 and 2.17 (Hölder boundedness of the single-layer potential and its gradient up to the boundary); S. N. Chandler-Wilde, C. R. Ross and B. Zhang, Proc. R. Soc. Lond. A 455 (1999), Sec. 3; C. Wu and J. Yang, arXiv:2406.06129v2, Sec. 4.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

/-- Near-`Γ` part of `upper_single_layer_interior_estimate`: the Hölder bound for the upper
single-layer potential and its gradient at points of a bounded `D₀ ⊆ D⁺` lying within a small
distance `η` of `Γ`. -/
theorem upper_single_layer_near_gamma_estimate (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ)
    (hk : 0 < k) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (a : ℝ) (ha : ∀ t, a < f t) :
    a < finf f →
    ∀ D0 : Set R2, IsOpen D0 → Bornology.IsBounded D0 → D0 ⊆ Dplus f →
      ∃ η > (0 : ℝ), ∃ C : ℝ, ∀ ψ : ℝ → ℂ, IsBC0AlphaGam f α ψ → ∀ x ∈ D0,
        (∃ t, ‖x - gpt f t‖ < η) →
        ‖singleLayer f k a 1 ψ x‖ ≤ C * holderNorm0 f α ψ ∧
        ‖fderiv ℝ (fun y => singleLayer f k a 1 ψ y) x‖ ≤ C * holderNorm0 f α ψ := by
  sorry

end RoughSurfaceScattering
