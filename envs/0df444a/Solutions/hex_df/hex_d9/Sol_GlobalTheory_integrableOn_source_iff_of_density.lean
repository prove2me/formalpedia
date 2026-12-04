-- Prove2me | solution 1 for GlobalTheory.integrableOn_source_iff_of_density
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:49:00.498995+00:00
-- url     : https://prove2.me/submissions/f49b9d79-c270-4c8b-81e7-9c3778a0daa3

import Mathlib
import Definitions.hex_31.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsClosedImmersionGenericPoint
import Definitions.hex_34.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AnalyticOnNhdFinChartIff
import Definitions.hex_13.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegrableMonomialMulConjComplexGaussian
import Definitions.hex_5b.hex_07.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MaMeasureB
import Definitions.hex_10.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnSourceIffOfDensity
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_2f.hex_dd.Thm_GlobalTheory_QCoh_IsFlatOver_restrict
import Theorems.hex_00.hex_32.Thm_ReciprocityTheory_AnForm_M_map_withDensity_integrable_integral
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.L2DbarEstimates (V cHess wd wdb bas)
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory.Points GlobalTheory.ChartGlue GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.FinChart
open scoped ContDiff ENNReal
open GlobalTheory
variable {e : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
namespace GlobalTheory
theorem _root_.solution (c : OpenPartialHomeomorph X (Fin e → ℂ))
    {μ : Measure X} {w : (Fin e → ℂ) → ℝ} (hw : ContinuousOn w c.target)
    (hw0 : ∀ y ∈ c.target, 0 ≤ w y) (hμ : ∀ S, MeasurableSet S → S ⊆ c.source →
      μ S = ∫⁻ y in c.target ∩ c.symm ⁻¹' S, ENNReal.ofReal (w y))
    {g : X → ℝ} (hg : Measurable g) :
    (IntegrableOn g c.source μ ↔ IntegrableOn (fun y => g (c.symm y) * w y) c.target) ∧
      ∫ x in c.source, g x ∂μ = ∫ y in c.target, g (c.symm y) * w y := by
  have hT := c.open_target.measurableSet
  have key : μ.restrict c.source =
      ((volume.restrict c.target).withDensity fun y => ENNReal.ofReal (w y)).map c.symm := by
    ext S hS
    rw [Measure.restrict_apply hS, hμ _ (hS.inter c.open_source.measurableSet) inter_subset_right,
      Measure.map_apply_of_aemeasurable ((c.continuousOn_symm.aemeasurable hT).mono_ac
        (withDensity_absolutelyContinuous _ _)) hS, withDensity_apply',
      Measure.restrict_restrict' hT]
    congr 2
    ext y
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, c.map_target h.2⟩⟩
  rw [IntegrableOn, key]
  exact map_withDensity_integrable_integral c.open_target c.continuousOn_symm hw hw0 hg
end GlobalTheory
