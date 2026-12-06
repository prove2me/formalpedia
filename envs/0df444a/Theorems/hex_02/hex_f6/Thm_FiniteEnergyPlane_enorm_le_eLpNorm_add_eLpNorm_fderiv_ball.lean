-- Prove2me | Theorems.hex_02.hex_f6.Thm_FiniteEnergyPlane_enorm_le_eLpNorm_add_eLpNorm_fderiv_ball
-- name    : FiniteEnergyPlane.enorm_le_eLpNorm_add_eLpNorm_fderiv_ball
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-05T23:50:03.769692+00:00
-- url     : https://prove2.me/theorems/02f6eff4-3b69-5fa1-9f77-2b13327e19f8
-- title:
--   Pointwise bound on the unit disk by the W^{1,p} norm, p > 2
-- statement:
--   Let $2 < p < \infty$ and let $E$ be a real Banach space. There is a constant $C \ge 0$ such that for every map $g : \mathbb{C} \to E$ of class $C^1$ on the open unit disk $B = B(0,1)$ and every $z \in B$,
--   $$\|g(z)\| \le C\,\big(\|g\|_{L^p(B)} + \|Dg\|_{L^p(B)}\big),$$
--   where $Dg$ is the real Fréchet derivative, measured in the operator norm.
--
--   **Role.** The interior sup-norm (Morrey/Sobolev embedding) bound $W^{1,p}(B) \hookrightarrow C^0$ on the unit disk with a constant independent of $g$; applied to $g$ and to $Dg$ it gives the $C^0$ and $C^1$ bounds by $W^{1,p}$ and $W^{2,p}$ norms.
--
--   **Formalization Note.** The bound is stated in `ℝ≥0∞` with `‖g z‖ₑ`, and `eLpNorm` on `volume.restrict (ball 0 1)`; the constant is `ENNReal.ofReal C`.
-- source:
--   Standard Sobolev embedding (Morrey); used in H. Hofer, Invent. Math. 114 (1993) § 3 and U. Hryniewicz, arXiv:1105.2077, Lemma 3.5

import Theorems.hex_65.hex_bf.Thm_JHolomorphic_enorm_sub_le_of_contDiffOn_ball
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

/-- Pointwise bound on the open unit disk by the `W^{1,p}` norm, `2 < p < ∞`. There is a constant
`C ≥ 0` such that every map `g : ℂ → E` of class `C¹` on the open unit disk `B` satisfies, at every
`z ∈ B`, `‖g z‖ ≤ C (‖g‖_{L^p(B)} + ‖Dg‖_{L^p(B)})`. -/
theorem enorm_le_eLpNorm_add_eLpNorm_fderiv_ball {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (p : ℝ≥0∞) (hp : 2 < p) (hp' : p < ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : ℂ → E, ContDiffOn ℝ 1 g (ball 0 1) → ∀ z ∈ ball (0 : ℂ) 1,
      ‖g z‖ₑ ≤ ENNReal.ofReal C * (eLpNorm g p (volume.restrict (ball 0 1)) +
        eLpNorm (fderiv ℝ g) p (volume.restrict (ball 0 1))) := by
  sorry

end FiniteEnergyPlane
