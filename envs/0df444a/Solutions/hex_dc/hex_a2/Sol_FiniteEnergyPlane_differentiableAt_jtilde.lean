-- Prove2me | solution 1 for FiniteEnergyPlane.differentiableAt_jtilde
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-18T20:59:29.747615+00:00
-- url     : https://prove2.me/submissions/d8ee9246-439e-41ef-94cd-655122d18043

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting
import Mathlib
import Theorems.hex_84.hex_19.Thm_FiniteEnergyPlane_jtilde_sub_jtilde_eq_comp
import Theorems.hex_37.hex_c1.Thm_FiniteEnergyPlane_contDiffAt_aCoord_proj
import Theorems.hex_d8.hex_ea.Thm_FiniteEnergyPlane_contDiffOn_jtilde_of_contDiff



/-!
# Differentiability of the symplectization structure at a point
-/

namespace FiniteEnergyPlane

open scoped ContDiff

theorem differentiableAt_jtilde_aux (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (y : V 1) (hy : y ≠ 0)
    (hJ : DifferentiableAt ℝ J (proj H y)) : DifferentiableAt ℝ (Jtilde H J) y := by
  have e : Jtilde H J = fun y => (J (proj H y)).comp
      (Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V 1)) y - Jtilde H (fun _ => 0) y) +
        Jtilde H (fun _ => 0) y := by
    funext y
    have h := sub_eq_iff_eq_add.1 (jtilde_sub_jtilde_eq_comp H J (fun _ => 0) y)
    rw [h, sub_zero]
  rw [e]
  have hp : DifferentiableAt ℝ (proj H) y :=
    (contDiffAt_aCoord_proj H hH y hy).2.differentiableAt (by simp)
  have hn : {y : V 1 | y ≠ 0} ∈ nhds y := isOpen_ne.mem_nhds hy
  have h1 : DifferentiableAt ℝ (Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V 1))) y :=
    ((contDiffOn_jtilde_of_contDiff H hH _ contDiff_const).contDiffAt hn).differentiableAt
      (by simp)
  have h2 : DifferentiableAt ℝ (Jtilde H (fun _ => (0 : V 1 →L[ℝ] V 1))) y :=
    ((contDiffOn_jtilde_of_contDiff H hH _ contDiff_const).contDiffAt hn).differentiableAt
      (by simp)
  exact ((hJ.comp y hp).clm_comp (h1.sub h2)).add h2

end FiniteEnergyPlane

open FiniteEnergyPlane

theorem solution (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (y : V 1) (hy : y ≠ 0)
    (hJ : DifferentiableAt ℝ J (proj H y)) : DifferentiableAt ℝ (Jtilde H J) y :=
  differentiableAt_jtilde_aux H hH J y hy hJ
