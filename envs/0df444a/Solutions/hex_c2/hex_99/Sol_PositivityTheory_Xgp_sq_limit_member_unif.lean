-- Prove2me | solution 1 for PositivityTheory.Xgp.sq_limit.member_unif
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:46:46.675942+00:00
-- url     : https://prove2.me/submissions/8243c9f0-d116-4748-983f-0c21f664ea82

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_35.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_TsgPolyVolPolyCoeffEven
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_5a.hex_3b.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_ContinuousOnLogNormSec
import Definitions.hex_53.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AnalyticSystemRegularityProperties
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_f6.hex_3c.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XSqLimit
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.sq_limit
open scoped ContDiff
variable {e : ℕ} {X : Type} [TopologicalSpace X]
namespace PositivityTheory.Xgp.sq_limit
theorem _root_.solution (A : FinHolAtlas e X) {U : Set X} (hU : IsOpen U) {ph : X → ℝ} {phT : ℝ → X → ℝ}
    (hC2 : ∀ j, ∀ K ⊆ (A.chart j).target ∩ (A.chart j).symm ⁻¹' U, IsCompact K →
      TendstoUniformlyOn (fun t => phT t ∘ (A.chart j).symm) (ph ∘ (A.chart j).symm) (𝓝[>] 0) K)
    {x : X} (hx : x ∈ U) {δ : ℝ} (hδ : 0 < δ) :
    ∃ V ∈ 𝓝 x, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ y ∈ V, |phT t y - ph y| < δ := by
  obtain ⟨j, hj⟩ := A.cover x
  have hO : IsOpen ((A.chart j).target ∩ (A.chart j).symm ⁻¹' U) :=
    (A.chart j).isOpen_inter_preimage_symm hU
  have hmem : A.chart j x ∈ (A.chart j).target ∩ (A.chart j).symm ⁻¹' U :=
    ⟨(A.chart j).map_source hj, by simpa [(A.chart j).left_inv hj] using hx⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO _ hmem
  have hK : Metric.closedBall (A.chart j x) (r / 2) ⊆ (A.chart j).target ∩ (A.chart j).symm ⁻¹' U :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hu := Metric.tendstoUniformlyOn_iff.1 (hC2 j _ hK (isCompact_closedBall _ _)) δ hδ
  refine ⟨(A.chart j).source ∩ (A.chart j) ⁻¹' Metric.ball (A.chart j x) (r / 2), ?_, ?_⟩
  · exact Filter.inter_mem ((A.chart j).open_source.mem_nhds hj)
      ((A.chart j).continuousAt hj (Metric.ball_mem_nhds _ (by linarith)))
  · filter_upwards [hu] with t ht y hy
    have h1 := ht (A.chart j y) (Metric.ball_subset_closedBall hy.2)
    simp only [Function.comp, (A.chart j).left_inv hy.1, Real.dist_eq] at h1
    rwa [abs_sub_comm] at h1
end PositivityTheory.Xgp.sq_limit
