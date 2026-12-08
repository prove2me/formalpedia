-- Prove2me | solution 1 for GlobalTheory.UnitaryEmbeddingGroup.unitaryEmbedding_hom_properties
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T03:58:51.635356+00:00
-- url     : https://prove2.me/submissions/be0b28e0-0643-4954-b636-421c2d84b38f

import Mathlib
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_e9.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryEmbeddingContinuousMulRational
import Definitions.hex_d5.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsRealFnNeZero
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_08.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryActionAtRealPlace
import Definitions.hex_0d.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnitaryEmbeddingStabilizer
import Theorems.hex_3a.hex_63.Thm_GlobalTheory_UnitaryEmbeddingGroup_mem_GfC_iff
import Theorems.hex_3f.hex_39.Thm_GlobalTheory_UnitaryEmbeddingGroup_mem_GinfC_iff
import Theorems.hex_21.hex_37.Thm_GlobalTheory_UnitaryEmbeddingGroup_map_eq_one_iff
import Theorems.hex_ce.hex_6c.Thm_GlobalTheory_UnitaryEmbeddingGroup_unitaryEmbedding_injective
import Theorems.hex_0e.hex_b6.Thm_GlobalTheory_UnitaryEmbeddingGroup_mem_rational_of_embedding_rational
import Theorems.hex_ec.hex_27.Thm_GlobalTheory_UnitaryEmbeddingGroup_unitaryEmbedding_fixes_vectors
import Theorems.hex_15.hex_0e.Thm_GlobalTheory_UnitaryEmbeddingGroup_mem_range_of_fix
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_7f.hex_fb.Thm_Formalism_IndefR_FWT_RhoIs_unique
import Theorems.hex_89.hex_a6.Thm_Formalism_IndefR_Lift_IsAdjOf_unique
import Theorems.hex_20.hex_f5.Thm_Formalism_IndefR_Lift_IsBu_unique
import Theorems.hex_f3.hex_37.Thm_Formalism_IndefR_Lift_IsIo_unique
import Theorems.hex_67.hex_a5.Thm_Formalism_IndefR_Lift_IsKap_unique
import Theorems.hex_2c.hex_cd.Thm_Formalism_IndefR_Lift_IsLamP_unique
import Theorems.hex_f3.hex_0f.Thm_Formalism_IndefR_Lift_IsThetaP_unique
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_45.hex_c2.Thm_GlobalTheory_AutFunCompare_embRel_iff
import Theorems.hex_77.hex_b2.Thm_GlobalTheory_CMVal_ExpAt_unique
import Theorems.hex_c8.hex_b5.Thm_GlobalTheory_CMVal_IsHeckeL_unique
import Theorems.hex_bf.hex_2a.Thm_GlobalTheory_CMVal_IsLatSum_unique
import Theorems.hex_f3.hex_1c.Thm_GlobalTheory_CMVal_IsToricSum_unique
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_45.hex_7c.Thm_GlobalTheory_Dec_IsFdegG_unique
import Theorems.hex_cf.hex_0b.Thm_GlobalTheory_Dec_IsOpOf_unique
import Theorems.hex_ba.hex_d7.Thm_GlobalTheory_FockCompare_RealAction_infMat_eq
import Theorems.hex_37.hex_96.Thm_GlobalTheory_FockCompare_RealAction_infMat_mem_UH
import Theorems.hex_75.hex_73.Thm_GlobalTheory_FramedBaseChange_unique
import Theorems.hex_5f.hex_27.Thm_GlobalTheory_FunObj_IsSquareConst_unique
import Theorems.hex_a6.hex_4d.Thm_GlobalTheory_FunObj_embRel_iff
import Theorems.hex_d1.hex_f7.Thm_GlobalTheory_GO_PlTie_WtEq_unique
import Theorems.hex_53.hex_ff.Thm_GlobalTheory_Grid_InCosetOf_unique
import Theorems.hex_d2.hex_90.Thm_GlobalTheory_Grow_IsQuotIntL1_unique
import Theorems.hex_00.hex_d6.Thm_GlobalTheory_HasQExpansion_unique
import Theorems.hex_b7.hex_4c.Thm_GlobalTheory_IdemModTwo_SplitAt_unique
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_cb.hex_ad.Thm_GlobalTheory_IndefiniteRowSideFullHecke_VolumePerpendicular_IsVol_unique
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_f6.hex_57.Thm_GlobalTheory_LFun_IsCont_unique
import Theorems.hex_a1.hex_9e.Thm_GlobalTheory_LGrp_HasGJValue_unique
import Theorems.hex_d3.hex_30.Thm_GlobalTheory_LGrp_HasGJ_unique
import Theorems.hex_fe.hex_08.Thm_GlobalTheory_Orb_IsCharFn_unique
import Theorems.hex_8b.hex_6c.Thm_GlobalTheory_Orb_IsQuotMeasure_unique
import Theorems.hex_2a.hex_af.Thm_GlobalTheory_PointAtPlaceHom_atTau_spec
import Theorems.hex_f7.hex_33.Thm_GlobalTheory_PointAtPlace_existsUnique_isAtTau
import Theorems.hex_32.hex_c5.Thm_GlobalTheory_PointAtPlace_infMat_eq
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_0d.hex_04.Thm_GlobalTheory_RealType_Emb_map_eq_one
import Theorems.hex_43.hex_e4.Thm_GlobalTheory_RealType_Emb_mem_inf
import Theorems.hex_16.hex_63.Thm_GlobalTheory_RealType_unitaryEmbedding_mul
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_RestrMeas_IsHaarProd_unique
import Theorems.hex_0a.hex_f3.Thm_GlobalTheory_SecGlue_Can_unique
import Theorems.hex_13.hex_a5.Thm_GlobalTheory_SecRingIso_Corresp_unique
import Theorems.hex_74.hex_bd.Thm_GlobalTheory_SecRingIso_FnCorresp_unique
import Theorems.hex_e6.hex_c4.Thm_GlobalTheory_SmoothForms_RealPts_infMat_eq
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_18.hex_9c.Thm_GlobalTheory_StepData_IsColChar_unique
import Theorems.hex_9e.hex_c5.Thm_GlobalTheory_TorusUnit_IsCharNear_unique
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_7f.hex_54.Thm_GlobalTheory_UU_TorusCompat_unique
import Theorems.hex_d7.hex_c4.Thm_GlobalTheory_UnitaryEmbeddingProperties_continuous_unitaryEmbedding
import Theorems.hex_85.hex_5f.Thm_GlobalTheory_UnitaryEmbeddingProperties_unitaryEmbedding_mul
import Theorems.hex_37.hex_9f.Thm_GlobalTheory_UnitaryEmbeddingProperties_unitaryEmbedding_rational
import Theorems.hex_38.hex_e2.Thm_GlobalTheory_VolHeckeCompare_infMat_eq
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.UnitaryEmbeddingGroup
namespace GlobalTheory.UnitaryEmbeddingGroup
theorem _root_.solution : ∀ (D : D7) (θ : InfFam D), IsInfFam θ → ∀ (A B : HSp D) (c : ℕ) (ε : D.host.E), ε ≠ 0 →
    ∀ d : HermitianOrthogonalExtensionData A B c ε, ∃ ι : GA D A →* GA D B, (∀ h, ι h = stabilizerEmbedding d h) ∧ Continuous ι ∧ Function.Injective ι ∧
      (∀ h, ι h ∈ GQ B ↔ h ∈ GQ A) ∧ (∀ h, ι h ∈ GfC B ↔ h ∈ GfC A) ∧ (∀ h, ι h ∈ GinfC B ↔ h ∈ GinfC A) ∧
      (∀ g, g ∈ ι.range ↔ HMul.hMul (mt B g) (d.a.map (incA D)) = d.a.map (incA D)) ∧
      (∀ h, HMul.hMul (mt B (ι h)) ((frameMat B A d.ι).map (incA D)) = HMul.hMul ((frameMat B A d.ι).map (incA D)) (mt A h)) ∧
      ∀ τ, ∀ k ∈ Formalism.QuantumDeterminants.UH (gramAt D A τ), ∃ k' ∈ Formalism.QuantumDeterminants.UH (gramAt D B τ), ι (atTau θ A τ k) = atTau θ B τ k' := by
  intro D θ hθ A B c ε hε d
  refine ⟨MonoidHom.mk' (stabilizerEmbedding d) (GlobalTheory.UnitaryEmbeddingProperties.unitaryEmbedding_mul d), fun h => rfl, GlobalTheory.UnitaryEmbeddingProperties.continuous_unitaryEmbedding d,
    unitaryEmbedding_injective d, fun h => ⟨mem_rational_of_embedding_rational d h, GlobalTheory.UnitaryEmbeddingProperties.unitaryEmbedding_rational d h⟩, fun h => ?_, fun h => ?_,
    fun g => ⟨?_, fun hg => ?_⟩, fun h => ((embRel_iff d h _).2 rfl).1, ?_⟩
  · show stabilizerEmbedding d h ∈ GfC B ↔ h ∈ GfC A
    rw [mem_GfC_iff, mem_GfC_iff, map_eq_one_iff d]
  · show stabilizerEmbedding d h ∈ GinfC B ↔ h ∈ GinfC A
    rw [mem_GinfC_iff, mem_GinfC_iff, map_eq_one_iff d]
  · rintro ⟨h, rfl⟩
    exact unitaryEmbedding_fixes_vectors d h
  · obtain ⟨h, e⟩ := mem_range_of_fix d hε g hg
    exact ⟨h, e⟩
  · intro τ k hk
    have hx := GlobalTheory.PointAtPlaceHom.atTau_spec hθ A τ hk
    have hk' := GlobalTheory.FockCompare.RealAction.infMat_mem_UH hθ B (stabilizerEmbedding d (atTau θ A τ k)) τ
    refine ⟨_, hk', ?_⟩
    have hy : IsAtTau θ B τ (infMat D.sp.cm.sig B.gram (θ τ) (stabilizerEmbedding d (atTau θ A τ k))) (stabilizerEmbedding d (atTau θ A τ k)) := by
      refine ⟨GlobalTheory.RealType.Emb_mem_inf d hx.1, rfl, fun τ' hτ' => ?_⟩
      have h2 := hx.2.2 τ' hτ'
      rw [GlobalTheory.FockCompare.RealAction.infMat_eq] at h2 ⊢
      exact GlobalTheory.RealType.Emb_map_eq_one d _ h2
    exact (GlobalTheory.PointAtPlace.existsUnique_isAtTau B τ θ hθ _ hk').unique hy (GlobalTheory.PointAtPlaceHom.atTau_spec hθ B τ hk')
end GlobalTheory.UnitaryEmbeddingGroup
