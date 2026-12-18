-- Prove2me | solution 1 for GlobalTheory.VertVanish.exists_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T00:34:40.048153+00:00
-- url     : https://prove2.me/submissions/4b8ce8eb-eefd-425e-ae7f-fb6017385e62

import Mathlib
import Definitions.hex_0f.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHtFunGenericIff
import Definitions.hex_1d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HypothesesX
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
import Definitions.hex_f5.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenericPointAsIdeal
import Definitions.hex_e2.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GenericFiniteMaps
import Definitions.hex_a1.hex_0c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ZeroSectionBase
import Definitions.hex_0c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteCohOfForallModification
import Definitions.hex_67.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualPullback
import Definitions.hex_03.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalSection
import Definitions.hex_6d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PushforwardTwistHomDualIso
import Definitions.hex_14.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannRochHomDualAverageStatement
import Definitions.hex_31.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagVarietyArithDimensionStatement
import Definitions.hex_65.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagVarietyValueUniqueStatement
import Definitions.hex_92.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BcDensEqOfGram
import Definitions.hex_ca.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleSectionsAvoidClosedPoints
import Definitions.hex_39.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedSubschemeModLProjective
import Definitions.hex_12.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartStatementHolds
import Definitions.hex_3e.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StalkCharZeroEssFiniteType
import Definitions.hex_cf.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenAbelianLocus
import Definitions.hex_bf.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsProperRelAmpleKTrivOfPull
import Definitions.hex_59.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProperOfAbelianEverywhere
import Definitions.hex_6c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RelativeAmpleCanonicalTrivialLocal
import Definitions.hex_92.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlowupDivisorAmpleCriterion
import Definitions.hex_29.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniformisationTrivialTorusAbelianLocus
import Definitions.hex_70.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLiftOfRangeSubset
import Definitions.hex_71.hex_31.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsIsoOfDensePartOfIsIntegral
import Definitions.hex_bc.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenericPointMemModuliOfMeetsAbelianLocus
import Definitions.hex_67.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianSchemeAndIsPrincipalPol
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_05.hex_26.Thm_GlobalTheory_AbLocusOpenGlobal_isOpen_abLocus_gmod
import Theorems.hex_3c.hex_68.Thm_GlobalTheory_AbelianLocusNormalisation_exists_pull
import Theorems.hex_7a.hex_f8.Thm_GlobalTheory_AbelianSubgroupFinite_exists_lift_of_range_subset
import Theorems.hex_77.hex_1b.Thm_GlobalTheory_AmpPull_exists_pull
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_b3.hex_0f.Thm_GlobalTheory_ArcData_polAt_of_point
import Theorems.hex_25.hex_44.Thm_GlobalTheory_BaseExpansionExists_exists_pull
import Theorems.hex_98.hex_e2.Thm_GlobalTheory_ClosedPts_exists_pull
import Theorems.hex_5a.hex_33.Thm_GlobalTheory_CoeffRings_coeff_isDedFrac
import Theorems.hex_6d.hex_93.Thm_GlobalTheory_CommPairing_exists_pull
import Theorems.hex_40.hex_28.Thm_GlobalTheory_CommutatorPairing_exists_pull
import Theorems.hex_12.hex_0f.Thm_GlobalTheory_DatUniq_exists_pull
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_64.hex_d6.Thm_GlobalTheory_EndAlg_exists_pull
import Theorems.hex_b7.hex_10.Thm_GlobalTheory_Ex_ArcF_charZero
import Theorems.hex_6e.hex_e3.Thm_GlobalTheory_Ex_Full_charZero
import Theorems.hex_28.hex_88.Thm_GlobalTheory_Ex_Mono_exists_pull
import Theorems.hex_a0.hex_b2.Thm_GlobalTheory_Ex_UnifModel_polAt_of_point
import Theorems.hex_50.hex_83.Thm_GlobalTheory_FamInt_exists_pull
import Theorems.hex_8e.hex_d8.Thm_GlobalTheory_FamilyModel_exists_pull
import Theorems.hex_d0.hex_83.Thm_GlobalTheory_FlagEmb_LeftInv_map
import Theorems.hex_2b.hex_6e.Thm_GlobalTheory_FlagZ_charZero
import Theorems.hex_db.hex_67.Thm_GlobalTheory_FlatModel_exists_affine_normal_domain
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_0c.hex_98.Thm_GlobalTheory_FrameGen_exists_pull
import Theorems.hex_34.hex_33.Thm_GlobalTheory_FramePull_exists_pull
import Theorems.hex_2f.hex_dd.Thm_GlobalTheory_Frames_NonzeroGenerates_exists_pull
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_GBasis_exists_pull
import Theorems.hex_08.hex_e2.Thm_GlobalTheory_GModStalk_charZero_essFiniteType_stalk
import Theorems.hex_33.hex_ae.Thm_GlobalTheory_GenericFibreSections_exists_pull
import Theorems.hex_03.hex_f7.Thm_GlobalTheory_GoodTrait_polAt_of_point
import Theorems.hex_f6.hex_0d.Thm_GlobalTheory_HomExt_exists_lift_of_range_subset
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_f4.hex_cf.Thm_GlobalTheory_IsPolynomialFunction_continuous
import Theorems.hex_c7.hex_25.Thm_GlobalTheory_LN_GenericPoint_jK_mem
import Theorems.hex_b2.hex_d6.Thm_GlobalTheory_LocM_Per_jK_mem
import Theorems.hex_e0.hex_01.Thm_GlobalTheory_ModelJoin_exists_pull
import Theorems.hex_55.hex_80.Thm_GlobalTheory_ModelRelCompare_densePart
import Theorems.hex_67.hex_ff.Thm_GlobalTheory_ModelSum_exists_pull
import Theorems.hex_b3.hex_b0.Thm_GlobalTheory_Models_Inhab_exists_pull
import Theorems.hex_03.hex_04.Thm_GlobalTheory_ModuliChart_exists_pull
import Theorems.hex_48.hex_fb.Thm_GlobalTheory_NormMulUniv_exists_pull
import Theorems.hex_30.hex_c6.Thm_GlobalTheory_PDivGroup_TorsionTower_LieCorr_semi
import Theorems.hex_27.hex_26.Thm_GlobalTheory_PPAS_exists_pull
import Theorems.hex_59.hex_45.Thm_GlobalTheory_PolLocal_exists_pull
import Theorems.hex_9f.hex_19.Thm_GlobalTheory_PolNormal_relAmple_kTriv_of_normal
import Theorems.hex_46.hex_2c.Thm_GlobalTheory_ProperOfAbelianFibres_isProper_of_polAt_of_abLocus
import Theorems.hex_46.hex_3d.Thm_GlobalTheory_PsiInPull_jK_mem
import Theorems.hex_73.hex_cf.Thm_GlobalTheory_PushInv_exists_pull
import Theorems.hex_6e.hex_02.Thm_GlobalTheory_QuotModel_densePart
import Theorems.hex_5a.hex_08.Thm_GlobalTheory_RigidSections_exists_pull
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_7d.hex_4a.Thm_GlobalTheory_SS_OrdMono_exists_pull
import Theorems.hex_a6.hex_ac.Thm_GlobalTheory_SecPullIso_exists_pull
import Theorems.hex_d4.hex_67.Thm_GlobalTheory_SectionLimit_exists_pull
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_e5.hex_6f.Thm_GlobalTheory_ShFam_Pad_Code_normal
import Theorems.hex_e2.hex_e2.Thm_GlobalTheory_SiegelComparison_exists_pull
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_63.hex_e1.Thm_GlobalTheory_SpreadSec_exists_pull
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_19.hex_73.Thm_GlobalTheory_TauPull_jK_mem
import Theorems.hex_8a.hex_d6.Thm_GlobalTheory_TorsionQk_exists_pull
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_73.hex_7f.Thm_GlobalTheory_UT_EndBaseChange_exists_pull
import Theorems.hex_c5.hex_c6.Thm_GlobalTheory_UU_exists_pull
import Theorems.hex_21.hex_56.Thm_GlobalTheory_UnitSec_exists_pull
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_57.hex_40.Thm_GlobalTheory_VeryAmplePow_exists_pull
import Theorems.hex_10.hex_34.Thm_GlobalTheory_ZH_SeriesAtPoint_exists_pull
import Theorems.hex_3a.hex_5e.Thm_GlobalTheory_ZH_TestVal_charZero
import Theorems.hex_75.hex_d4.Thm_GlobalTheory_ZH_TwSec_exists_pull
import Theorems.hex_a8.hex_d2.Thm_GlobalTheory_ZH_WeightZeroUnit_charZero
import Theorems.hex_59.hex_4c.Thm_GlobalTheory_ZJ_Core_Test_charZero
import Theorems.hex_51.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_abLocusOne
import Theorems.hex_ca.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_abLocus_pullback
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous
import Theorems.hex_de.hex_69.Thm_ReciprocityTheory_L2DbarEstimates_Y_WeightedAtlas_SmoothFn_continuous
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
open GlobalTheory.CovTestDR GlobalTheory.VdmRec
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.VertVanish
open GlobalTheory.CechPic Limits MonoidalCategory CartesianMonoidalCategory GlobalTheory.PolLocal
open scoped CategoryTheory.Obj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Geo.Tor.Host E} {Dw : Geo.Tor.Datum H}
  {l : Geo.Tor.Level H} {Xo : Geo.Tor.Moduli Dw l} {c : Geo.Tor.Coeff l}
  (Z : Geo.Tor.Model Xo c (algebraMap (𝓞 c.F) c.F))
namespace GlobalTheory.VertVanish
theorem _root_.solution {x : Z.X} (hx : x ∈ abLocus Z.t.G) : ∃ (U : Z.X.Opens) (hU : IsAffineOpen U), x ∈ U ∧
    ∃ (t : SAB H (Sp Γ(Z.X, U))) (_ : SABMap t Z.t hU.fromSpec),
      IsProper t.G.hom ∧ Out.RelAmple t.G t.PP.L ∧ Out.KTriv t.G t.PP.L := by
  obtain ⟨_, -, -, h₁, h₂, h₃, h₄⟩ := GlobalTheory.ModelRelCompare.densePart Z (GlobalTheory.CoeffRings.coeff_isDedFrac E H l c).1
  have hN : GlobalTheory.IsNormalScheme Z.X := (GlobalTheory.isNormalScheme_iff _).2 Z.normal
  obtain ⟨U, hU, _, hxU, hle, hic⟩ := GlobalTheory.FlatModel.exists_affine_normal_domain
    ⟨_, GlobalTheory.AbLocusOpenGlobal.isOpen_abLocus_gmod Z⟩ hx
  have := (GlobalTheory.GModStalk.charZero_essFiniteType_stalk E H Dw l Xo c Z x).1
  have : CharZero Γ(Z.X, U) := (Z.X.presheaf.germ U x hxU).hom.charZero
  have : IsNoetherianRing Γ(Z.X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  obtain ⟨t, ⟨m⟩⟩ := exists_pull (S' := Sp Γ(Z.X, U)) hU.fromSpec Z.t
  have hg : Set.range (Out.jK Γ(Z.X, U) ≫ hU.fromSpec) ⊆ Set.range Z.j := by
    rintro _ ⟨q, rfl⟩
    obtain ⟨v, hv⟩ := h₃.denseRange.exists_mem_open U.isOpen ⟨x, hxU⟩
    obtain ⟨p, hp⟩ := hU.range_fromSpec.ge hv
    have hs : Out.jK Γ(Z.X, U) q ⤳ p := specializes_iff_forall_open.2 fun W hW hpW =>
      GlobalTheory.LN.GenericPoint.jK_mem hW ⟨p, hpW⟩ q
    obtain ⟨v', -, e⟩ := Flat.generalizingMap Z.j (hp ▸ hs.map hU.fromSpec.continuous)
    exact ⟨v', e⟩
  obtain ⟨y, hy⟩ := GlobalTheory.HomExt.exists_lift_of_range_subset Z.j _ hg
  have hP := GlobalTheory.GoodTrait.polAt_of_point Z m _ y hy
  have hp := GlobalTheory.ProperOfAbelianFibres.isProper_of_polAt_of_abLocus E H _ t hP (Set.eq_univ_of_forall fun q =>
    (abLocus_pullback abLocusOne Z.t.semi m.cart.1 q).1 (hle (hU.range_fromSpec.le ⟨q, rfl⟩)))
  exact ⟨U, hU, hxU, t, m, hp, GlobalTheory.PolNormal.relAmple_kTriv_of_normal hic t hp hP⟩
end GlobalTheory.VertVanish
