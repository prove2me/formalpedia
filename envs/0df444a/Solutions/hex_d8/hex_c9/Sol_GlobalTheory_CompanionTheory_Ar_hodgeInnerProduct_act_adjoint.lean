-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.hodgeInnerProduct_act_adjoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:54:12.167486+00:00
-- url     : https://prove2.me/submissions/6b049058-b0d2-4157-95dc-d920bf91e60f

import Mathlib
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_3f.hex_05.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeHermitianFormExistsStatement
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_b6.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniqueLinearLiftOfHolomorphicAbelianVariet
import Definitions.hex_72.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLinearOfIsMonHom
import Definitions.hex_78.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SubsingletonPrimeSpectrum
import Definitions.hex_10.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_EqZeroOfSumEmbeddingSmul
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_32.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_StalkUnitsSymmGm
import Definitions.hex_46.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstOfNormPeriodic
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_bb.hex_58.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeInnerProductAdjoint
import Theorems.hex_78.hex_1d.Thm_GlobalTheory_CompanionTheory_Ar_HodgeAdj_exists_linear_compare
import Theorems.hex_16.hex_c2.Thm_GlobalTheory_CompanionTheory_Ar_HodgeAdj_lft_unique
import Theorems.hex_dc.hex_ab.Thm_GlobalTheory_CompanionTheory_Ar_HodgeAdj_isTangent_lft
import Theorems.hex_ce.hex_37.Thm_GlobalTheory_CompanionTheory_Ar_HodgeAdj_SAB_exists_isRos
import Theorems.hex_a3.hex_a9.Thm_GlobalTheory_CompanionTheory_Ar_HodgeAdj_isCommMonObj_of_pullback
import Theorems.hex_14.hex_1c.Thm_GlobalTheory_CompanionTheory_Ar_HodgeAdj_exists_endo
import Theorems.hex_4f.hex_c5.Thm_GlobalTheory_CompanionTheory_Ar_HodgeAdj_isTanAt_comp
import Theorems.hex_19.hex_51.Thm_GlobalTheory_CompanionTheory_Ar_HodgeIP_isLB
import Theorems.hex_85.hex_ba.Thm_GlobalTheory_CompanionTheory_Ar_HodgeUniq_isDiff_comp
import Theorems.hex_d5.hex_62.Thm_GlobalTheory_CompanionTheory_Ar_conj_hermForm
import Theorems.hex_b4.hex_2c.Thm_GlobalTheory_CompanionTheory_Ar_lieModel_exists
import Theorems.hex_f9.hex_75.Thm_GlobalTheory_Ex_Arch_FibRos_exists_ros_down
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_df.hex_de.Thm_GlobalTheory_FrameValue_genVal_rosati
import Theorems.hex_a9.hex_1d.Thm_GlobalTheory_GeneratorFunctor_Pt_congr
import Theorems.hex_5e.hex_a3.Thm_GlobalTheory_GeneratorLaw_Rep_congr
import Theorems.hex_de.hex_d4.Thm_GlobalTheory_GtBaseChange_lbIso_refl
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_04.hex_b6.Thm_GlobalTheory_HomLinear_isDiff_comp
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_8d.hex_80.Thm_GlobalTheory_PolBaseChange_lbIso_refl
import Theorems.hex_11.hex_c1.Thm_GlobalTheory_SecTwist_lbIso_refl
import Theorems.hex_17.hex_86.Thm_GlobalTheory_T_hodge_hermitian_form_exists
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_6c.hex_b3.Thm_GlobalTheory_lbIso_refl
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HodgeAdj
namespace GlobalTheory.CompanionTheory.Ar
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (X : Scheme.{0}) (t : SAB H X) (z : Spec (CommRingCat.of ℂ) ⟶ X) (v w : epsAt z ⟶ t.G) (a : 𝓞 E) (c : ℂ), (∃ (t' : SAB H (Sp ℂ)) (_ : SABMap t' t z), IsProper t'.G.hom ∧ Out.RelAmple t'.G t'.PP.L) → IsTanAt t.G z v → IsTanAt t.G z w → (HodgeIP t.G t.PP.L z (v ≫ t.act.act a) w c ↔ HodgeIP t.G t.PP.L z v (w ≫ t.act.act (H.bar a)) c) := by
  intro E _ _ _ H X t z v w a c hfib hv hw
  obtain ⟨V, _, _, ⟨M⟩⟩ := lieModel_exists X t.G ℂ z
  obtain ⟨h, hh, -, -⟩ := GlobalTheory.T.hodge_hermitian_form_exists E H X t z V M hfib
  haveI := t.act.hom a
  haveI := t.act.hom (H.bar a)
  obtain ⟨x', hx'⟩ := M.onto _ (isTanAt_comp (t.act.act a) hv)
  obtain ⟨y', hy'⟩ := M.onto _ (isTanAt_comp (t.act.act (H.bar a)) hw)
  obtain ⟨x, rfl⟩ := M.onto v hv
  obtain ⟨y, rfl⟩ := M.onto w hw
  rw [← hx', ← hy', hh, hh]
  suffices e : h x' y = h x y' by rw [e]
  obtain ⟨hL, -, -, A, _, φ, g, u, Hm, χ, v₁, w₁, α, β, hpb, hAH, e₁, e₂, d₁, d₂, -⟩ := (hh x y _).2 rfl
  haveI := isCommMonObj_of_pullback hpb
  obtain ⟨f, _, hf⟩ := exists_endo hpb (t.act.act a)
  obtain ⟨f', _, hf'⟩ := exists_endo hpb (t.act.act (H.bar a))
  obtain ⟨F, hF⟩ := exists_linear_compare u u f
  obtain ⟨F', hF'⟩ := exists_linear_compare u u f'
  obtain ⟨r, hr⟩ := SAB_exists_isRos t a
  have hLφ : (t.PP.L.pull φ).IsLB := LB.isLB_pull t.PP.isLB φ
  obtain ⟨wi, hwi⟩ := GlobalTheory.PolBaseChange.lbIso_refl hLφ
  obtain ⟨s, hs, -⟩ := GlobalTheory.Ex.Arch.FibRos.exists_ros_down hpb t.PP.isLB hLφ hwi (MonObj.one_comp _) (MonObj.one_comp _) hf hf' hr
  have adj := (GlobalTheory.FrameValue.genVal_rosati hLφ hAH hF hF' s hs.1 hs.2).1
  have t₁ : IsTangent v₁ := by
    rw [lft_unique hpb e₁]
    exact isTangent_lft hpb (M.tan x)
  have t₂ : IsTangent w₁ := by
    rw [lft_unique hpb e₂]
    exact isTangent_lft hpb (M.tan y)
  have c₁ : HodgeIP t.G t.PP.L z (M.pt x') (M.pt y) (Real.pi * (β ⬝ᵥ Hm.mulVec (star (F α)))) :=
    ⟨hL, M.tan _, M.tan _, A, inferInstance, φ, g, u, Hm, χ, v₁ ≫ f, w₁, F α, β, hpb, hAH,
      by rw [hx', Over.comp_left, Over.comp_left, Category.assoc, hf, ← Category.assoc, e₁], e₂,
      GlobalTheory.HomLinear.isDiff_comp u u f F hF t₁ d₁, d₂, rfl⟩
  have c₂ : HodgeIP t.G t.PP.L z (M.pt x) (M.pt y') (Real.pi * (F' β ⬝ᵥ Hm.mulVec (star α))) :=
    ⟨hL, M.tan _, M.tan _, A, inferInstance, φ, g, u, Hm, χ, v₁, w₁ ≫ f', α, F' β, hpb, hAH, e₁,
      by rw [hy', Over.comp_left, Over.comp_left, Category.assoc, hf', ← Category.assoc, e₂], d₁,
      GlobalTheory.HomLinear.isDiff_comp u u f' F' hF' t₂ d₂, rfl⟩
  rw [← (hh _ _ _).1 c₁, ← (hh _ _ _).1 c₂]
  congr 1
  have := congrArg (starRingEnd ℂ) (adj α β)
  rwa [conj_hermForm hAH.1, conj_hermForm hAH.1] at this
end GlobalTheory.CompanionTheory.Ar
