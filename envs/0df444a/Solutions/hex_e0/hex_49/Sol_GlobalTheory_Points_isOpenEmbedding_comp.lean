-- Prove2me | solution 1 for GlobalTheory.Points.isOpenEmbedding_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T14:22:35.399593+00:00
-- url     : https://prove2.me/submissions/be626020-0e96-4369-8257-03c9e4f77907

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_6e.hex_2d.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_LiftChartIdeal
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Theorems.hex_b4.hex_b9.Thm_GlobalTheory_Points_range_comp_of_isOpenImmersion

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Points
open AlgebraicGeometry CategoryTheory Limits Topology Filter TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {C : Type} [CommRing C] {X Y Z : Scheme.{0}}
variable [TopologicalSpace C]
namespace GlobalTheory.Points
theorem _root_.solution (j : X ⟶ Y) [IsOpenImmersion j] :
    IsOpenEmbedding fun x : Sp C ⟶ X => x ≫ j := by
  refine ⟨⟨isInducing_of_tendsto (continuous_comp j) fun x l H => tendsto_iff.2 fun U hU => ?_,
    fun x y h => (cancel_mono j).1 h⟩, ?_⟩
  · have hle : U ≤ j ⁻¹ᵁ j ''ᵁ U := (j.preimage_image_eq U).ge
    obtain ⟨h1, h2⟩ := tendsto_iff.1 H (j ''ᵁ U) (le_preimage_comp x j hle hU)
    have h3 : ∀ᶠ y in l, ⊤ ≤ y ⁻¹ᵁ U := by
      filter_upwards [h1] with y hy using le_preimage_mono y (j.preimage_image_eq U).le hy
    refine ⟨h3, fun f => ?_⟩
    have key : ∀ y : Sp C ⟶ X, ⊤ ≤ y ⁻¹ᵁ U →
        valR (y ≫ j) (j ''ᵁ U) ((j.appIso U).inv.hom f) = valR y U f := by
      intro y hy
      rw [← valR_appLE y j hle hy, ← CommRingCat.comp_apply, Scheme.Hom.appIso_inv_appLE]
      exact valR_res y le_rfl hy f
    have h4 := h2 ((j.appIso U).inv.hom f)
    rw [key x hU] at h4
    refine h4.congr' ?_
    filter_upwards [h3] with y hy using key y hy
  · rw [range_comp_of_isOpenImmersion]
    exact isOpen_setOf_le_preimage _
end GlobalTheory.Points
