-- Prove2me | solution 1 for GlobalTheory.AdaptedChart.continuousOn_of_charts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:07:34.336648+00:00
-- url     : https://prove2.me/submissions/bf4d68b7-e7ff-4804-8cb4-4b7636cf9342

import Mathlib
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_9e.hex_60.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExt
import Definitions.hex_05.hex_53.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshMoll
import Definitions.hex_92.hex_cc.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshBasic
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_8c.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryLocalChartExists
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HermFrame.opNorm_zero



set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M Topology Metric
noncomputable section
open GlobalTheory GlobalTheory.AdaptedChart
variable {D : ℕ} {Y : Type} [TopologicalSpace Y]
namespace GlobalTheory.AdaptedChart
theorem _root_.solution {E : Type} [TopologicalSpace E] (A : FinHolAtlas D Y) {U : Set Y}
    (hU : IsOpen U) {f : Y → E}
    (hf : ∀ j, ContinuousOn (f ∘ (A.chart j).symm) ((A.chart j).target ∩ (A.chart j).symm ⁻¹' U)) :
    ContinuousOn f U := by
  intro y hy
  obtain ⟨j, hj⟩ := A.cover y
  have hT : IsOpen ((A.chart j).target ∩ (A.chart j).symm ⁻¹' U) :=
    (A.chart j).isOpen_inter_preimage_symm hU
  have hmem : A.chart j y ∈ (A.chart j).target ∩ (A.chart j).symm ⁻¹' U :=
    ⟨(A.chart j).map_source hj, by simpa [(A.chart j).left_inv hj] using hy⟩
  have h1 : ContinuousAt (f ∘ (A.chart j).symm) (A.chart j y) :=
    (hf j).continuousAt (hT.mem_nhds hmem)
  have h2 : ContinuousAt ((f ∘ (A.chart j).symm) ∘ A.chart j) y :=
    h1.comp ((A.chart j).continuousAt hj)
  have h3 : (f ∘ (A.chart j).symm) ∘ A.chart j =ᶠ[𝓝 y] f := by
    filter_upwards [(A.chart j).open_source.mem_nhds hj] with z hz
    simp [(A.chart j).left_inv hz]
  exact (h2.congr h3).continuousWithinAt
end GlobalTheory.AdaptedChart
