-- Prove2me | Theorems.hex_3f.hex_e9.Thm_FiniteEnergyPlane_enorm_sub_le_halfBall_of_contDiffOn
-- name    : FiniteEnergyPlane.enorm_sub_le_halfBall_of_contDiffOn
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-03T11:28:10.893593+00:00
-- url     : https://prove2.me/theorems/3fe917de-90b4-55e9-90c9-f2a94f9b1ae7
-- title:
--   Scale-invariant oscillation bound on half-balls centred on the real axis, p > 2
-- statement:
--   Let $p>2$ and let $E$ be a real Banach space. There is a constant $C$ with the following property. Let $x_0\in\mathbb R$, $r>0$, and let $g:\mathbb C\to E$ be continuous on $B(x_0,4r)\cap\{\operatorname{Im}z\ge0\}$ and of class $C^1$ on $U=B(x_0,4r)\cap\{\operatorname{Im}z>0\}$. Then for every $z\in B(x_0,r)$ with $\operatorname{Im}z>0$
--   $$\|g(z)-g(x_0)\|\le C\,r^{1-2/p}\,\|Dg\|_{L^p(U)}.$$
--
--   No differentiability of $g$ on the real axis is assumed; the centre $x_0$ itself lies on the axis.
--
--   Role: the half-ball version of the scale-invariant Morrey oscillation bound `JHolomorphic.enorm_sub_le_of_contDiffOn_ball`, used to make the values of a map near a boundary point uniformly close to its boundary value.
--
--   **Formalization Note** $Dg$ is `fderiv ℝ g` and the norm is `eLpNorm (fderiv ℝ g) (ENNReal.ofReal p) (volume.restrict U)`; the left side is the extended norm `‖g z - g x₀‖ₑ` and the factor enters as `ENNReal.ofReal (C * r ^ (1 - 2 / p))`.
-- source:
--   Standard (Morrey's inequality); cf. D. Gilbarg and N. Trudinger, Elliptic Partial Differential Equations of Second Order, §7.8

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

/-- Oscillation bound on half-balls centred on the real axis, `p > 2`. There is a constant `C`
such that for every real `x₀`, every `r > 0` and every `g`, continuous on
`B(x₀, 4r) ∩ {Im z ≥ 0}` and `C¹` on `B(x₀, 4r) ∩ {Im z > 0}`, and every `z ∈ B(x₀, r)` with
`Im z > 0`, `‖g z - g x₀‖ ≤ C r^{1-2/p} ‖Dg‖_{L^p(B(x₀,4r) ∩ {Im z > 0})}`. -/
theorem enorm_sub_le_halfBall_of_contDiffOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (p : ℝ) (hp : 2 < p) :
    ∃ C : ℝ, ∀ (x₀ r : ℝ), 0 < r → ∀ g : ℂ → E,
      ContinuousOn g (ball (x₀ : ℂ) (4 * r) ∩ {z : ℂ | 0 ≤ z.im}) →
      ContDiffOn ℝ 1 g (ball (x₀ : ℂ) (4 * r) ∩ {z : ℂ | 0 < z.im}) →
      ∀ z ∈ ball (x₀ : ℂ) r ∩ {z : ℂ | 0 < z.im}, ‖g z - g x₀‖ₑ ≤
        ENNReal.ofReal (C * r ^ (1 - 2 / p)) * eLpNorm (fderiv ℝ g) (ENNReal.ofReal p)
          (volume.restrict (ball (x₀ : ℂ) (4 * r) ∩ {z : ℂ | 0 < z.im})) := by
  sorry

end FiniteEnergyPlane
