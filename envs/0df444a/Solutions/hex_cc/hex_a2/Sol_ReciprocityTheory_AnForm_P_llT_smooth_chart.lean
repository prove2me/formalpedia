-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.llT_smooth_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:06:47.866176+00:00
-- url     : https://prove2.me/submissions/9f3653f3-7945-4ded-bd47-427a1ff97076

import Definitions.hex_fc.hex_39.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjectiveLineSecondChartSymmOfNe
import Definitions.hex_17.hex_85.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjLineChartTarget
import Theorems.hex_2b.hex_67.Thm_ReciprocityTheory_AnForm_P_llT_chart_eq
import Theorems.hex_2b.hex_1d.Thm_ReciprocityTheory_AnForm_P_contDiffOn_llTChart
import Theorems.hex_0e.hex_11.Thm_ReciprocityTheory_AnForm_P_llT_near_pole
import Theorems.hex_ce.hex_e2.Thm_ReciprocityTheory_AnForm_M_contDiff_fsQ
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_38.hex_e2.Thm_ReciprocityTheory_AnForm_M_projLineAtlas_chart1
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_d9.hex_a7.Thm_ReciprocityTheory_AnForm_P_fsGk_one
import Theorems.hex_a0.hex_ea.Thm_ReciprocityTheory_AnForm_P_fsGk_zero
import Theorems.hex_e5.hex_8b.Thm_ReciprocityTheory_AnForm_P_isOpen_goodSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply
attribute [local simp] ReciprocityTheory.AnForm.P.fsGk_one
attribute [local simp] ReciprocityTheory.AnForm.P.fsGk_zero



set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P
open MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas Filter Topology
open scoped ContDiff
noncomputable section
namespace ReciprocityTheory.AnForm.P
theorem _root_.solution (t : ℝ) (ht : 0 < t) (ht0 : t ≤ T0) (j : Fin 2) :
    ContDiffOn ℝ ∞ (llT t ∘ (p1.chart j).symm) ((p1.chart j).target ∩ (p1.chart j).symm ⁻¹' Set.univ) := by
  obtain ⟨δ, hδ, hpole⟩ := llT_near_pole t ht ht0
  intro w _
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases hw : j = 1 → w 0 ≠ 0
  · have hmem : {w : Fin 1 → ℂ | j = 1 → w 0 ≠ 0} ∈ 𝓝 w := (isOpen_goodSet j).mem_nhds hw
    refine ((contDiffOn_llTChart t ht ht0 j).contDiffAt hmem).congr_of_eventuallyEq ?_
    filter_upwards [hmem] with w' hw'
    exact llT_chart_eq t j w' hw'
  · push Not at hw
    obtain ⟨rfl, hw0⟩ := hw
    have hmem : {w : Fin 1 → ℂ | fsQ w < δ} ∈ 𝓝 w :=
      (isOpen_lt contDiff_fsQ.continuous continuous_const).mem_nhds (by simp [fsQ, hw0, hδ])
    refine (contDiffAt_const (c := -Real.log (Real.log (1 / t)))).congr_of_eventuallyEq ?_
    filter_upwards [hmem] with w' hw'
    show llT t ((p1.chart (1 : Fin 2)).symm w') = _
    rw [projLineAtlas_chart1]
    exact hpole w' hw'
end ReciprocityTheory.AnForm.P
