-- Prove2me | Theorems.hex_3e.hex_b7.Thm_JHolomorphic_enorm_le_halfPlane_of_tsupport_subset_ball
-- name    : JHolomorphic.enorm_le_halfPlane_of_tsupport_subset_ball
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-30T17:42:07.944944+00:00
-- url     : https://prove2.me/theorems/3eb7bb5b-f0fe-540b-b4e7-130eaa213464
-- title:
--   Sup bound on the closed upper half-plane for C^1 functions supported in a disc centred on the real axis, p > 2
-- statement:
--   Let $p>2$ and let $E$ be a finite-dimensional real vector space. Write $H=\{z\in\mathbb C:\ \operatorname{Im}z>0\}$. There is a constant $C$ with the following property. Let $c\in\mathbb R$, $\rho>0$, and let $\xi:\mathbb C\to E$ be continuous on $\{\operatorname{Im}z\ge0\}$, of class $C^1$ on $H$, with $\operatorname{tsupport}\xi\subseteq B(c,\rho)$ and with partial derivatives $\xi_s=D\xi(\cdot)1$, $\xi_t=D\xi(\cdot)i$ in $L^p(H)$. Then for every $z$ with $\operatorname{Im}z\ge0$
--   $$\|\xi(z)\|\le C\,\rho^{1-2/p}\big(\|\xi_s\|_{L^p(H)}+\|\xi_t\|_{L^p(H)}\big).$$
--
--   No differentiability of $\xi$ on the real axis is assumed.
--
--   Role: a scale-invariant Morrey-type sup bound for compactly supported functions on the closed half-plane that are only $C^1$ in the open half-plane, as needed in boundary regularity of pseudoholomorphic half-disks with totally real boundary (compare `JHolomorphic.enorm_le_of_hasWeakPartialsOn_ball` on the whole plane).
--
--   **Formalization Note** $H$ is `{z : ℂ | 0 < z.im}`; $\xi_s$ is `fderiv ℝ ξ z 1` and $\xi_t$ is `fderiv ℝ ξ z Complex.I`; norms are `eLpNorm … (ENNReal.ofReal p) (volume.restrict H)`; the left side is the extended norm `‖ξ z‖ₑ` and the factor $C\rho^{1-2/p}$ enters as `ENNReal.ofReal (C * ρ ^ (1 - 2 / p))`. The disc is `ball (c : ℂ) ρ`. The constant $C$ depends only on $p$ (and $E$).
-- source:
--   D. Gilbarg and N. S. Trudinger, Elliptic Partial Differential Equations of Second Order, § 7.8

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting

namespace JHolomorphic

open MeasureTheory Metric
open scoped ContDiff

/-- Sup bound on the closed upper half-plane, `p > 2`. Write `H = {Im z > 0}`. There is a
constant `C` such that for every real `c`, every `ρ > 0` and every `ξ : ℂ → E` that is continuous
on the closed half-plane `{Im z ≥ 0}`, of class `C¹` on `H`, with `tsupport ξ` contained in the
disc `B(c, ρ)` centred on the real axis, and with partial derivatives `ξₛ = Dξ(·) 1`,
`ξₜ = Dξ(·) i` in `L^p(H)`, one has `‖ξ(z)‖ ≤ C ρ^{1-2/p} (‖ξₛ‖_{L^p(H)} + ‖ξₜ‖_{L^p(H)})` for
every `z` with `Im z ≥ 0`. -/
theorem enorm_le_halfPlane_of_tsupport_subset_ball {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (p : ℝ) (hp : 2 < p) :
    ∃ C : ℝ, ∀ (c ρ : ℝ), 0 < ρ → ∀ ξ : ℂ → E, ContinuousOn ξ {z : ℂ | 0 ≤ z.im} →
      ContDiffOn ℝ 1 ξ {z : ℂ | 0 < z.im} → tsupport ξ ⊆ ball (c : ℂ) ρ →
      MemLp (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p) (volume.restrict {z : ℂ | 0 < z.im}) →
      MemLp (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
        (volume.restrict {z : ℂ | 0 < z.im}) →
      ∀ z : ℂ, 0 ≤ z.im → ‖ξ z‖ₑ ≤ ENNReal.ofReal (C * ρ ^ (1 - 2 / p)) *
        (eLpNorm (fun z => fderiv ℝ ξ z 1) (ENNReal.ofReal p)
            (volume.restrict {z : ℂ | 0 < z.im}) +
          eLpNorm (fun z => fderiv ℝ ξ z Complex.I) (ENNReal.ofReal p)
            (volume.restrict {z : ℂ | 0 < z.im})) := by
  sorry

end JHolomorphic
