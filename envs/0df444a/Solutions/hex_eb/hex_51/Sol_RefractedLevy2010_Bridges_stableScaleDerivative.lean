-- Prove2me | solution 1 for RefractedLevy2010.Bridges.stableScaleDerivative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:10:00.061268+00:00
-- url     : https://prove2.me/submissions/52cbe526-6405-418b-a062-fd578c6832ea

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_8d.hex_fa.Thm_RefractedLevy2010_Bridges_mittagLefflerRealDifferentiable

open MeasureTheory Set Filter RefractedLevy2010
open scoped Topology
noncomputable section

theorem solution (α c y : ℝ) (hα : 1 < α) (hc : 0 < c) (hy : 0 < y) :
    deriv (stableScale α c) y =
      (α-1) * deriv (mittagLeffler (α-1)) (-c*y^(α-1)) * y^(α-2) := by
  let β := α-1
  have hβ : 0 < β := sub_pos.mpr hα
  let F (t : ℝ) := (1-mittagLeffler β (-c*t^β))/c
  have hE := (Bridges.mittagLefflerRealDifferentiable β hβ (-c*y^β)).hasDerivAt
  have hr := (Real.hasDerivAt_rpow_const (p := β) (Or.inl hy.ne')).const_mul (-c)
  have hg := ((hE.comp y hr).const_sub 1).div_const c
  have he : (stableScale α c) =ᶠ[𝓝 y] F := by
    filter_upwards [Ioi_mem_nhds hy] with t ht
    exact if_neg ht.not_gt
  have hg' := (hg.congr_of_eventuallyEq he).deriv
  rw [hg']
  change _ = (α-1) * deriv (mittagLeffler β) (-c*y^β) * y^(α-2)
  rw [show α-2 = β-1 by dsimp [β]; ring]
  field_simp [hc.ne']
  ring
