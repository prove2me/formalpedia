-- Prove2me | solution 1 for GlobalTheory.LieRead.fibAt_interior
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T18:24:52.795668+00:00
-- url     : https://prove2.me/submissions/94c50cbb-ebc5-413b-8c8a-8c9944948c96

import Mathlib
import Definitions.hex_05.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelSt
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_80.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DemaillyRegularisation_c3be44530b344356
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_3f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LieAlgebraMaps
import Definitions.hex_bb.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiFibrationLieLatticeFullStatement
import Definitions.hex_b4.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StepLatZero
import Definitions.hex_34.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdmissibleRepresentationFactorisation
import Definitions.hex_9d.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPointNumberFieldModelStatement
import Definitions.hex_39.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalPointNumberFieldStatement
import Definitions.hex_9d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalPointClosedPointImageStatement
import Definitions.hex_c8.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPointOverNumberFieldStatement
import Definitions.hex_30.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieBasisCardEqDimStatement
import Definitions.hex_a8.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InteriorPointSemiFibration
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_c8.hex_23.Thm_GlobalTheory_ArcUnique_IsFibre_cancel
import Theorems.hex_a3.hex_a1.Thm_GlobalTheory_AugCot_map_comp
import Theorems.hex_c4.hex_c3.Thm_GlobalTheory_Conormal_map_comp
import Theorems.hex_39.hex_41.Thm_GlobalTheory_ConstLie_Tr_cancel
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_b0.hex_4b.Thm_GlobalTheory_FamRep_IsTM_cancel
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_25.hex_f3.Thm_GlobalTheory_FramedBaseChange_cancel
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_27.hex_e5.Thm_GlobalTheory_ModelSum_map_comp
import Theorems.hex_11.hex_38.Thm_GlobalTheory_MorAlg_IsPull_cancel
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_13.hex_d6.Thm_GlobalTheory_ParameterRoot_cancel
import Theorems.hex_51.hex_6f.Thm_GlobalTheory_PolFibre_cancel
import Theorems.hex_d2.hex_fe.Thm_GlobalTheory_RepUniq_NoZero_cancel
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_44.hex_8f.Thm_GlobalTheory_Serre_IsLinearHom_int
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_Serre_Lie_map_comp
import Theorems.hex_50.hex_82.Thm_GlobalTheory_ShFam_Descent_BM_cancel
import Theorems.hex_f8.hex_b0.Thm_GlobalTheory_SheafLES_map_comp
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_42.hex_00.Thm_GlobalTheory_SqZero_IsAway_cancel
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_a1.hex_7d.Thm_GlobalTheory_T_flag_point_number_field_model
import Theorems.hex_15.hex_a3.Thm_GlobalTheory_T_flag_point_over_number_field
import Theorems.hex_3c.hex_f5.Thm_GlobalTheory_T_lie_basis_card_eq_dim
import Theorems.hex_c7.hex_aa.Thm_GlobalTheory_T_toroidal_point_closed_point_image
import Theorems.hex_db.hex_6d.Thm_GlobalTheory_T_toroidal_point_number_field
import Theorems.hex_56.hex_6d.Thm_GlobalTheory_ThetaAffineGlue_IsMap_cancel
import Theorems.hex_e0.hex_8c.Thm_GlobalTheory_ThetaCocycle_PullsBack_cancel
import Theorems.hex_44.hex_8e.Thm_GlobalTheory_ThetaSpecialise_PSec_cancel
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_3f.hex_7f.Thm_GlobalTheory_UU_IsCPMap_cancel
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_97.hex_ff.Thm_GlobalTheory_ZH_CrdIso_cancel
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_89.hex_d6.Thm_GlobalTheory_ZM_TMap_cancel
import Theorems.hex_17.hex_1c.Thm_GlobalTheory_powGr_map_comp
import Theorems.hex_54.hex_87.Thm_P2M_Formalism_L2_PjFree_regular__int_f20b464cd2c4
import Theorems.hex_4f.hex_b3.Thm_P2M_Formalism_L2_Pj_regular__int_b2f6c2b2cf1a
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_da.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_cancel
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3
import Theorems.hex_9f.hex_53.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.LieHt GlobalTheory.HeightParts
open GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LieRead
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal
set_option autoImplicit false
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.LieRead
namespace GlobalTheory.LieRead
theorem _root_.solution : Hypotheses2 → HypothesesH → OnObj fun D O _ _ H _ => ∀ y : Pt O.s, y ∈ H.int → ∃ (K : Type) (_ : Field K) (_ : NumberField K) (F : SemiFib K) (ι : K →+* Qb), F.P₀.g = D.R.f * O.N ∧ FibTie O y F ι := by
  intro _ _ D O _ _ A T H h y hy
  have hb := (h.ht.int y).1 hy
  obtain ⟨K, _, _, ι, jF, yK, uK, h1, h2, h3, h4⟩ := GlobalTheory.T.flag_point_number_field_model O.s.T.Z y
  have hK : yK (IsLocalRing.closedPoint K) ∉ genBd O.s.T.Z := by
    intro hm
    apply hb
    have e : (spMap ι) (IsLocalRing.closedPoint Qb) = IsLocalRing.closedPoint K := Subsingleton.elim _ _
    show y.y (IsLocalRing.closedPoint Qb) ∈ _
    rw [← h2]
    show yK ((spMap ι) (IsLocalRing.closedPoint Qb)) ∈ _
    rw [e]
    exact hm
  obtain ⟨yO, hO⟩ := GlobalTheory.T.toroidal_point_number_field O.s.T.Z K jF yK h3
  obtain ⟨P₀, θ, hθ, hL⟩ := GlobalTheory.T.toroidal_point_closed_point_image O.s.T.Z K yK hK
  obtain ⟨v₀, hv₀, -⟩ := GlobalTheory.T.flag_point_over_number_field O.s.T.Z y K ι jF yK uK h1 h2 h3 h4 P₀ θ hθ _ rfl
  have hg : P₀.g = (letters O.S.Dw).length := GlobalTheory.T.lie_basis_card_eq_dim K P₀ _ v₀ hv₀
  obtain ⟨v, hv, hvu⟩ := GlobalTheory.T.flag_point_over_number_field O.s.T.Z y K ι jF yK uK h1 h2 h3 h4 P₀ θ hθ P₀.g hg
  letI : GrpObj ((Over.pullback yO).obj O.s.T.Z.t.G) := Functor.grpObjObj
  have hψ := isGrpPullback_pullback O.s.T.Z.t.G yO
  have w : θ ≫ O.s.T.Z.t.G.hom = (P₀.A.hom ≫ spMap (algebraMap (𝓞 K) K)) ≫ yO := by
    rw [Category.assoc, hO]; exact hθ.1.w
  let φ : P₀.A.left ⟶ ((Over.pullback yO).obj O.s.T.Z.t.G).left := pullback.lift θ (P₀.A.hom ≫ spMap (algebraMap (𝓞 K) K)) w
  have hφψ : φ ≫ pullback.fst O.s.T.Z.t.G.hom yO = θ := pullback.lift_fst _ _ _
  have hfib : IsGrpPullback P₀.A ((Over.pullback yO).obj O.s.T.Z.t.G) (spMap (algebraMap (𝓞 K) K)) φ := by
    refine IsGrpPullback.cancel hψ ?_ (pullback.lift_snd _ _ _)
    rw [hφψ, hO]
    exact hθ
  refine ⟨K, inferInstance, inferInstance,
    ⟨P₀, (Over.pullback yO).obj O.s.T.Z.t.G, IsSemiAbelian.pullback yO O.s.T.Z.t.G O.s.T.Z.t.semi, φ, hfib, v, hv⟩,
    ι, ?_, ?_⟩
  · show P₀.g = _
    rw [hg]
    exact length_letters O.S
  · refine ⟨jF, yO, pullback.fst _ _, h1, ?_, hψ, ?_, hg, ?_⟩
    · rw [spMap, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
      change spMap ι ≫ spMap (algebraMap (𝓞 K) K) ≫ yO = _
      rw [hO, ← Category.assoc, h2]
    · show LBIso (O.s.T.Z.t.PP.L.pull (φ ≫ _)) P₀.L
      rw [hφψ]
      exact hL
    · intro k x hx
      show _ = _ ≫ (v k).left ≫ φ ≫ _
      rw [hφψ, hvu k x hx, h4]
end GlobalTheory.LieRead
