-- Prove2me | solution 1 for GlobalTheory.IwLevel.quotGlobal_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T14:48:39.93943+00:00
-- url     : https://prove2.me/submissions/317458f3-e580-47b7-93cc-ebdf92c1e9cd

import Mathlib
import Definitions.hex_b3.hex_69.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_ChainOfKernelsUnique
import Definitions.hex_1d.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_QuotientIsAbelianSchemeOfQuotientScheme
import Definitions.hex_02.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GlueSchemesOverOpensAlongCocycle
import Definitions.hex_05.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAbelianQuotientAffineCoverStatement
import Definitions.hex_f4.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalQuotientTransitionIsomorphismsStatement
import Definitions.hex_68.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalQuotientTransitionCocycleStatement
import Definitions.hex_a4.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGluedQuotientMapOfLocalQuotientsStatement
import Definitions.hex_fb.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPullbackGluedQuotientKernelPairOfCoverStatement
import Definitions.hex_62.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GluedQuotientMapFiniteFlatSurjectiveStatement
import Definitions.hex_f8.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianSchemeOfChartsSurjectiveImageStatement
import Definitions.hex_ce.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotGlobalHolds
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_cc.hex_b6.Thm_GlobalTheory_AbelianQuotient_exists_grpObj
import Theorems.hex_08.hex_c4.Thm_GlobalTheory_AlgGroupAdic_exists_grpObj
import Theorems.hex_43.hex_3f.Thm_GlobalTheory_AlgGroup_exists_grpObj
import Theorems.hex_ee.hex_9a.Thm_GlobalTheory_ArtinKernel_exists_glue
import Theorems.hex_4a.hex_d8.Thm_GlobalTheory_CocycleGlue_exists_glue
import Theorems.hex_ba.hex_08.Thm_GlobalTheory_CosetQuotient_exists_grpObj
import Theorems.hex_8c.hex_14.Thm_GlobalTheory_CubeFrame_exists_glue
import Theorems.hex_94.hex_41.Thm_GlobalTheory_FamRep_exists_glue
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_43.hex_d4.Thm_GlobalTheory_GaloisDescent_exists_grpObj
import Theorems.hex_38.hex_50.Thm_GlobalTheory_GeneratorLaw_exists_grpObj
import Theorems.hex_47.hex_30.Thm_GlobalTheory_GenericIso_GenericRel_comm
import Theorems.hex_5e.hex_7c.Thm_GlobalTheory_GlueModels_exists_glue
import Theorems.hex_24.hex_aa.Thm_GlobalTheory_GroupGlue_exists_glue
import Theorems.hex_ca.hex_c4.Thm_GlobalTheory_GroupGlue_exists_grpObj
import Theorems.hex_f8.hex_36.Thm_GlobalTheory_GrpDescent_exists_grpObj
import Theorems.hex_03.hex_60.Thm_GlobalTheory_GrpSpread_exists_grpObj
import Theorems.hex_85.hex_cb.Thm_GlobalTheory_HolSecAlg_exists_glue
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_6d.hex_2b.Thm_GlobalTheory_KS_Square_exists_glue
import Theorems.hex_e5.hex_71.Thm_GlobalTheory_PartialBundleGlue_exists_glue
import Theorems.hex_17.hex_4b.Thm_GlobalTheory_PullHermitian_exists_glue
import Theorems.hex_b6.hex_51.Thm_GlobalTheory_RigidBundleGlue_exists_glue
import Theorems.hex_4f.hex_bd.Thm_GlobalTheory_SS_exists_glue
import Theorems.hex_61.hex_b0.Thm_GlobalTheory_SecSpread_exists_glue
import Theorems.hex_cf.hex_49.Thm_GlobalTheory_SelfCube_exists_glue
import Theorems.hex_71.hex_34.Thm_GlobalTheory_T_exists_abelianQuotient_affineCover
import Theorems.hex_83.hex_8b.Thm_GlobalTheory_T_exists_gluedQuotientMap_of_local_quotients
import Theorems.hex_9b.hex_5b.Thm_GlobalTheory_T_exists_local_quotient_transition_isomorphisms
import Theorems.hex_95.hex_63.Thm_GlobalTheory_T_gluedQuotientMap_finite_flat_surjective
import Theorems.hex_31.hex_ff.Thm_GlobalTheory_T_isAbelianScheme_of_charts_surjective_image
import Theorems.hex_ee.hex_48.Thm_GlobalTheory_T_isPullback_gluedQuotient_kernelPair_of_cover
import Theorems.hex_0e.hex_4b.Thm_GlobalTheory_T_local_quotient_transition_cocycle
import Theorems.hex_6a.hex_30.Thm_GlobalTheory_ThetaAffineGlue_exists_glue
import Theorems.hex_45.hex_2f.Thm_GlobalTheory_ThickGlue_exists_glue
import Theorems.hex_a4.hex_30.Thm_GlobalTheory_TorusQuotientGlue_exists_glue
import Theorems.hex_19.hex_9b.Thm_GlobalTheory_ZH_FrameNorm_exists_glue
import Theorems.hex_68.hex_e7.Thm_GlobalTheory_ZH_GlueTheta_exists_glue
import Theorems.hex_9b.hex_ac.Thm_GlobalTheory_ZH_PowSec_exists_glue
import Theorems.hex_27.hex_23.Thm_GlobalTheory_ZM_UnivProp_exists_glue
import Theorems.hex_d0.hex_09.Thm_ReciprocityTheory_ChartRestriction_G_DVR_FlatBC_exists_glue
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_d4.hex_72.Thm_ReciprocityTheory_L2DbarEstimates_E_comm
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.IwLevel
namespace GlobalTheory.IwLevel
theorem _root_.solution : QuotGlobal := by
  intro S _ A _ H _ i hA hi hm hf hfl
  have := hA.comm
  choose B instB q hq using GlobalTheory.T.exists_abelianQuotient_affineCover S A H i hA hi hm hf hfl
  have hfin : ∀ j, IsFinite (q j).left := fun j => (hq j).2.2.1
  have hflat : ∀ j, Flat (q j).left := fun j => (hq j).2.2.2.1
  have hsurj : ∀ j, Surjective (q j).left := fun j => (hq j).2.2.2.2.1
  have hqc : ∀ j, QuasiCompact (q j).left := fun j => by have := hfin j; infer_instance
  have hsq : ∀ j, _ := fun j => (hq j).2.2.2.2.2
  obtain ⟨b, hb1, hb2, hchar⟩ := GlobalTheory.T.exists_local_quotient_transition_isomorphisms S S.affineCover A H i B q hflat hsurj hqc hsq
  have hcoc := GlobalTheory.T.local_quotient_transition_cocycle S S.affineCover A H i B q b hflat hsurj hqc hb1 hchar
  obtain ⟨G0, F, ψ, hψ, hψ2⟩ := GlobalTheory.CocycleGlue.exists_glue (fun j => S.affineCover.X j) (fun j => (B j).left)
    (fun j => S.affineCover.f j) (fun j => inferInstance) (fun j => (B j).hom)
    (fun j k => pullback ((B j).hom ≫ S.affineCover.f j) (S.affineCover.f k)) (fun j k => pullback.fst _ _) b
    (fun j k => by rw [hb1]; exact IsPullback.of_hasPullback _ _) hb2 hcoc
  obtain ⟨Qm, hQF, hQm⟩ := GlobalTheory.T.exists_gluedQuotientMap_of_local_quotients S S.affineCover A H i B q b G0 F ψ hchar (fun j k => (hψ2 j k).w)
    (fun j => (hψ j).w)
  let G : Over S := Over.mk F
  let Q : A ⟶ G := Over.homMk Qm hQF
  have hpb : IsPullback ((fst H A ≫ i) * snd H A) (snd H A) Q Q :=
    GlobalTheory.T.isPullback_gluedQuotient_kernelPair_of_cover S S.affineCover A H G i Q B ψ q hψ hQm hsq
  obtain ⟨hQfin, hQfl, hQs⟩ := GlobalTheory.T.gluedQuotientMap_finite_flat_surjective S S.affineCover A G Q B ψ q hψ hQm hfin hflat hsurj
  have : IsCommMonObj A := hA.comm
  have : IsMonHom i := hi
  have : QuasiCompact Q.left := inferInstance
  obtain ⟨instG, hcomm, hhom, -⟩ := GlobalTheory.AbelianQuotient.exists_grpObj i Q hpb
  exact ⟨G, instG, Q, GlobalTheory.T.isAbelianScheme_of_charts_surjective_image S S.affineCover A G Q B ψ hA hcomm hQs hψ (fun j => (hq j).1), hhom, hQfin, hQfl, hQs, hpb⟩
end GlobalTheory.IwLevel
