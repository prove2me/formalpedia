-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Rec.comp_over
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:32:03.622267+00:00
-- url     : https://prove2.me/submissions/890c0006-e6b8-41b8-bb65-a163e5780f23

import Mathlib
import Definitions.hex_42.hex_d9.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CInfGood
import Definitions.hex_f7.hex_db.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BcMapBcVec
import Definitions.hex_ef.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_FlatChernWeightEqOfIndependence
import Definitions.hex_8b.hex_a6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_OnbMat
import Definitions.hex_42.hex_25.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_RegularFormsIsBundleProjectiveCover
import Definitions.hex_17.hex_e9.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TwistedDualRegularFormsFiniteCover
import Definitions.hex_30.hex_41.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CuspOnto
import Definitions.hex_c4.hex_03.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_AdelicGLLastRowAndDetModuleUnderLeftMultiplicati
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_93.hex_3e.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_LamLevel
import Definitions.hex_a6.hex_f8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ThmFlatA
import Definitions.hex_80.hex_9f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatDegree
import Definitions.hex_0e.hex_a7.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_SmallOnTower
import Definitions.hex_bd.hex_c7.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_RankBound
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Definitions.hex_32.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompHt
import Definitions.hex_23.hex_ec.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LogMeanShares_LogMeanStatements_HSClaim
import Definitions.hex_ea.hex_a6.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LogMeanShares_LogMeanStatements_ShareLow
import Definitions.hex_0a.hex_8b.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LogMeanShares_LogMeanStatements_LineDegreeClosedFormula
import Definitions.hex_b4.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_SpecFirstDetFormNeZero
import Definitions.hex_f0.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionsGenericIndicators
import Definitions.hex_68.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsBijectiveKappa
import Definitions.hex_f8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivComp
import Definitions.hex_74.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GeometricLiftsOfFrames
import Definitions.hex_40.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CoefficientFieldAlgClosedInFunctionFieldsOfPerio
import Definitions.hex_06.hex_f8.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieGenDense
import Definitions.hex_e1.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CompactificationCompEquiv
import Theorems.hex_35.hex_41.Thm_GlobalTheory_CompanionTheory_Ar_Rec_CompOver_dom_zero
import Theorems.hex_7a.hex_1a.Thm_GlobalTheory_CompanionTheory_Ar_Rec_CompOver_one_mem_weight_zero_sections
import Theorems.hex_2b.hex_b2.Thm_GlobalTheory_CompanionTheory_Ar_Rec_CompOver_mem_secZ_zero
import Theorems.hex_73.hex_52.Thm_GlobalTheory_CompanionTheory_Ar_Rec_CompOver_rdU_apply
import Theorems.hex_8d.hex_a8.Thm_GlobalTheory_CompanionTheory_Ar_Rec_CompOver_fnAlgClosed_of_card
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b5.hex_5f.Thm_Formalism_L2_Pj_evalAt_mul
import Theorems.hex_9c.hex_83.Thm_Formalism_L2_Pj_evalAt_zero
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_e3.hex_ff.Thm_GlobalTheory_AffineThickening_Lifts_mul_zero
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_88.hex_fe.Thm_GlobalTheory_CompBij_exists_bijection
import Theorems.hex_1e.hex_62.Thm_GlobalTheory_CompBij_frames_nonempty
import Theorems.hex_b2.hex_73.Thm_GlobalTheory_CompModel_rdU_apply
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_6b.hex_41.Thm_GlobalTheory_CompanionTheory_Ar_Rec_sections_generic_indicators
import Theorems.hex_0a.hex_bb.Thm_GlobalTheory_DeRham_IsLieImage_sub_mem
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_74.hex_ee.Thm_GlobalTheory_ShFam_FinalTheorems_unf
import Theorems.hex_a3.hex_46.Thm_GlobalTheory_ShFam_UnfFam_unf
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Inst Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec
open scoped Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec
open CompOver
namespace GlobalTheory.CompanionTheory.Ar.Rec
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (r : ℕ) (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r) (h : GenFrEx Xo c) (e : Comp Xo c → Rul Xo c), CompLaws U h e → ∀ σ, GoodEmb c σ → ∃ κ : Comp Xo c ≃ (U σ).Comp, (∀ Z k, Over (U σ) (e Z) k ↔ k = κ Z) ∧ ∀ Z k, k ≠ κ Z → ∀ y ∈ ((U σ).X k).dom, rdU (U σ) (e Z) k y = 0 ∧ ∀ a, ∀ f ∈ cuspOn U h a Z, rdU (U σ) f k y = 0 := by
  intro E _ _ _ H Dw l Xo c r U h e hL σ hσ
  have hF : FnAlgClosed Xo c :=
    fnAlgClosed_of_card (U c.F.val.toRingHom) rfl (hL.unf _ rfl) h (hL.unTest _ rfl) hL.genT hL.comps
  have hU := hL.unf σ hσ
  obtain ⟨κ, hb, ht, -⟩ := GlobalTheory.CompBij.exists_bijection (U σ) hσ hU hF h
  obtain ⟨i1, -, i3, -, -, -⟩ := GlobalTheory.CompanionTheory.Ar.Rec.sections_generic_indicators E H Dw l Xo c r U h e hL
  have hone := hL.unTest σ hσ
  have hv0 : ∀ Z Z', Z' ≠ Z → ∀ x ∈ ((U σ).X (κ Z')).dom, rdU (U σ) (e Z) (κ Z') x = 0 :=
    fun Z Z' hne x hx => (ht Z' 0 0 dom_zero (e Z) (hL.e_sec Z)).1 ((hL.e_val Z).2 Z' hne) x hx
  have hv1 : ∀ Z, ∀ x ∈ ((U σ).X (κ Z)).dom, rdU (U σ) (e Z) (κ Z) x = 1 := by
    intro Z x hx
    have h0 := (ht Z 0 0 dom_zero (e Z - 1) (sub_mem (hL.e_sec Z) one_mem_weight_zero_sections)).1 (by
      show evA (genFr h Z) (hL.genT Z) (e Z - 1) = 0
      rw [map_sub, map_one]
      exact sub_eq_zero.2 (hL.e_val Z).1) x hx
    have e1 : rdU (U σ) (e Z - 1) (κ Z) x = toC (evR Xo c (e Z - 1) ((U σ).un (κ Z) ⟨x, hx⟩)) :=
      rdU_apply (U σ) _ (κ Z) ⟨x, hx⟩
    have e2 : rdU (U σ) (e Z) (κ Z) x = toC (evR Xo c (e Z) ((U σ).un (κ Z) ⟨x, hx⟩)) :=
      rdU_apply (U σ) _ (κ Z) ⟨x, hx⟩
    have e3 : evR Xo c (e Z - 1) ((U σ).un (κ Z) ⟨x, hx⟩) = evR Xo c (e Z) ((U σ).un (κ Z) ⟨x, hx⟩) - 1 := by
      show evA ((U σ).un (κ Z) ⟨x, hx⟩) (hone _ _) (e Z - 1) = evA ((U σ).un (κ Z) ⟨x, hx⟩) (hone _ _) (e Z) - 1
      rw [map_sub, map_one]
    rw [e1, e3] at h0
    rw [e2]
    exact sub_eq_zero.1 h0
  refine ⟨Equiv.ofBijective κ hb, fun Z k => ⟨fun ho => ?_, fun hk => ?_⟩, fun Z k hk y hy => ?_⟩
  · obtain ⟨Z', rfl⟩ := hb.2 k
    by_contra hne
    have hZ' : Z' ≠ Z := fun e' => hne (by rw [e']; rfl)
    obtain ⟨x, hx⟩ := GlobalTheory.CompBij.frames_nonempty ((U σ).X (κ Z'))
    have h1 := ho x hx
    rw [hv0 Z Z' hZ' x hx] at h1
    exact zero_ne_one h1
  · subst hk
    exact hv1 Z
  · obtain ⟨Z', rfl⟩ := hb.2 k
    have hZ' : Z' ≠ Z := fun e' => hk (by rw [e']; rfl)
    refine ⟨hv0 Z Z' hZ' y hy, fun a f hf => ?_⟩
    have hf1 : f ∈ secZ Xo c a := (Submodule.mem_inf.1 (Submodule.mem_inf.1 hf).1).1
    have hf2 : evC h Z' f = 0 := by
      have h2 := (Submodule.mem_inf.1 hf).2
      have h3 := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 h2 Z') hZ'
      exact h3
    have hg : f * e Z' = 0 := by
      refine i1 (a + 0) _ (i3 a 0 f hf1 _ (mem_secZ_zero (hL.e_sec Z'))) fun W => ?_
      show evR Xo c (f * e Z') (genFr h W) = 0
      rw [show evR Xo c (f * e Z') (genFr h W) = evC h W f * evC h W (e Z') from evalAt_mul _ _ f _ _]
      by_cases hW : W = Z'
      · subst hW
        rw [hf2, zero_mul]
      · rw [(hL.e_val Z').2 W hW, mul_zero]
    have e1 : rdU (U σ) f (κ Z') y = toC (evR Xo c f ((U σ).un (κ Z') ⟨y, hy⟩)) :=
      rdU_apply (U σ) _ (κ Z') ⟨y, hy⟩
    have e2 : rdU (U σ) (e Z') (κ Z') y = toC (evR Xo c (e Z') ((U σ).un (κ Z') ⟨y, hy⟩)) :=
      rdU_apply (U σ) _ (κ Z') ⟨y, hy⟩
    have e3 : evR Xo c f ((U σ).un (κ Z') ⟨y, hy⟩) * evR Xo c (e Z') ((U σ).un (κ Z') ⟨y, hy⟩) = 0 := by
      have e5 : evR Xo c (f * e Z') ((U σ).un (κ Z') ⟨y, hy⟩) =
          evR Xo c f ((U σ).un (κ Z') ⟨y, hy⟩) * evR Xo c (e Z') ((U σ).un (κ Z') ⟨y, hy⟩) := evalAt_mul _ _ f _ _
      rw [← e5, hg]
      exact evalAt_zero _ _ _
    have e4 : evR Xo c (e Z') ((U σ).un (κ Z') ⟨y, hy⟩) = 1 := (e2.symm.trans (hv1 Z' y hy))
    rw [e4, mul_one] at e3
    rw [e1]
    exact e3
end GlobalTheory.CompanionTheory.Ar.Rec
