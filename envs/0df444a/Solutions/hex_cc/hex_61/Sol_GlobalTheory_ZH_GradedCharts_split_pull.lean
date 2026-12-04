-- Prove2me | solution 1 for GlobalTheory.ZH.GradedCharts.split_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:28:42.877541+00:00
-- url     : https://prove2.me/submissions/43d876ff-df6d-445e-8f31-5d7b36a4ccdc

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_e9.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBasisAdaptedToIdempotents
import Definitions.hex_28.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBasisLatticeNear
import Definitions.hex_9e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsMaximalComapMaximalIdealOO
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
import Definitions.hex_4a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniqueIsRatio
import Definitions.hex_ae.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UniformisedTestDimensionsAndSplitFibre
import Definitions.hex_a6.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsNeZeroOfLe
import Definitions.hex_31.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LePreimageOpenPartIffTestCoordinates
import Definitions.hex_97.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomGenericPoint
import Definitions.hex_3e.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SpanRowsClassZeroEqInvariantStatement
import Definitions.hex_fc.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGeometricTestMapClassicalPointStatement
import Definitions.hex_7d.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsoSpecialFibreTestGeometricTestStatement
import Definitions.hex_78.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorusActionWeightedChartsStatement
import Definitions.hex_ce.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LeOfClosedPoints
import Theorems.hex_cf.hex_9f.Thm_GlobalTheory_ZH_GradedCharts_mul_comp_hom
import Theorems.hex_bd.hex_4e.Thm_GlobalTheory_ZH_GradedCharts_hasWt_iff
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.GradedCharts
open GlobalTheory.ProjSpace GlobalTheory.ZJ Matrix
variable {S : Scheme.{0}} {H H' : Over S} [GrpObj H] [GrpObj H'] (e : H ≅ H') [IsMonHom e.hom]
  {X : Type} [AddCommGroup X] (i : splitTorus S X ⟶ H')
namespace GlobalTheory.ZH.GradedCharts
theorem _root_.solution (C : Charts H'.left) [IsAffineHom e.hom.left] {d : ℕ} {c : Fin d → C.Cl} (h : C.Split c) :
    (C.pull e.hom.left).Split c := by
  obtain ⟨hc, i, hi⟩ := h
  have : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget S).map e.hom))
  have := hi.hom
  refine ⟨?_, i ≫ e.inv, inferInstance, fun a Y t g k => ?_, fun a j hj => (hasWt_iff e i _ _ _).2 (hi.inv a j hj),
    fun a j k hj => (hasWt_iff e i _ _ _).2 (hi.wt a j k hj), fun k x => ?_, fun a u hu => ?_⟩
  · rw [← Over.w e.hom]
    exact MorphismProperty.of_isPullback (P := @GeometricallyConnected)
      (IsPullback.of_horiz_isIso (fst := e.hom.left) (g := 𝟙 S) ⟨(Category.comp_id _).symm⟩) hc
  · have := hi.stable a Y t (g ≫ e.hom) k
    rw [← mul_comp_hom] at this
    exact this
  · obtain ⟨a, j, hj, hx⟩ := hi.bpf k (e.hom.left x)
    exact ⟨a, j, hj, (Scheme.preimage_basicOpen e.hom.left _).le hx⟩
  · obtain ⟨u, rfl⟩ := (ConcreteCategory.bijective_of_isIso (e.hom.left.app (C.W a))).2 u
    have h1 := Subring.mem_map.2 ⟨u, hi.gen a u ((hasWt_iff e i _ _ _).1 hu), (rfl : (e.hom.left.app (C.W a)).hom u = _)⟩
    rw [RingHom.map_closure] at h1
    refine Subring.closure_mono ?_ h1
    rintro _ ⟨_, ⟨v, rfl⟩ | ⟨j, hj, rfl⟩, rfl⟩
    · refine Or.inl ⟨v, ?_⟩
      have : ∀ (f : H.left ⟶ S) (_ : e.hom.left ≫ H'.hom = f), f.appLE ⊤ (e.hom.left ⁻¹ᵁ C.W a) le_top =
          H'.hom.appLE ⊤ (C.W a) le_top ≫ e.hom.left.app (C.W a) := by
        rintro _ rfl
        rw [← Scheme.Hom.appLE_eq_app]
        exact (Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _).symm
      exact congrArg (fun φ => φ.hom v) (this _ (Over.w e.hom))
    · exact Or.inr ⟨j, hj, rfl⟩
end GlobalTheory.ZH.GradedCharts
