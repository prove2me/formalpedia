-- Prove2me | solution 1 for GlobalTheory.BirigidLift.exists_lift_of_cupSquare
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T12:48:44.824204+00:00
-- url     : https://prove2.me/submissions/e4503870-8635-470a-99e2-98fea764a111

import Mathlib
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_b1.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftLeftFst
import Definitions.hex_28.hex_50.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_BiadditiveOfTrivAxes
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_65.hex_99.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsWithoutCohomology
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_6e.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdditiveLiftIff
import Theorems.hex_e9.hex_fa.Thm_GlobalTheory_BirigidLift_evc_of_cls
import Theorems.hex_1d.hex_45.Thm_GlobalTheory_BirigidLift_exists_hom
import Theorems.hex_2f.hex_10.Thm_GlobalTheory_BirigidLift_additive_ev
import Theorems.hex_6e.hex_88.Thm_GlobalTheory_BirigidLift_pull_evc_eq
import Theorems.hex_a1.hex_20.Thm_GlobalTheory_BirigidLift_exists_dual_pair
import Theorems.hex_68.hex_fe.Thm_Formalism_HN_duality
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_87.hex_83.Thm_GlobalTheory_AbDual_IsCorrForm_adjoint
import Theorems.hex_10.hex_45.Thm_GlobalTheory_AbDual_IsCorrForm_pull
import Theorems.hex_98.hex_44.Thm_GlobalTheory_AbDual_IsDual_isPerfect
import Theorems.hex_35.hex_93.Thm_GlobalTheory_AbDual_IsPerfect_swap
import Theorems.hex_17.hex_c1.Thm_GlobalTheory_AbDual_cls_ev
import Theorems.hex_89.hex_1a.Thm_GlobalTheory_AbLaw_CechOne_IsCocycle_swap
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_3b.hex_27.Thm_GlobalTheory_AlgGroupAdic_exists_hom
import Theorems.hex_99.hex_36.Thm_GlobalTheory_AlgGroup_exists_hom
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_0d.hex_cc.Thm_GlobalTheory_AnalyticHom_exists_hom
import Theorems.hex_a1.hex_97.Thm_GlobalTheory_CechPic_cls_pull
import Theorems.hex_93.hex_4e.Thm_GlobalTheory_CoverGlue_exists_hom
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_b7.hex_08.Thm_GlobalTheory_FullSpread_GeomAt_push
import Theorems.hex_96.hex_44.Thm_GlobalTheory_FunDescent_exists_hom
import Theorems.hex_9b.hex_dc.Thm_GlobalTheory_GaugeHom_exists_hom
import Theorems.hex_ef.hex_2c.Thm_GlobalTheory_GenScheme_exists_hom
import Theorems.hex_02.hex_2f.Thm_GlobalTheory_GenSpread_exists_hom
import Theorems.hex_25.hex_2e.Thm_GlobalTheory_GeneratorLaw_exists_hom
import Theorems.hex_51.hex_78.Thm_GlobalTheory_HeckeTate_IsUnimod_adj
import Theorems.hex_eb.hex_6f.Thm_GlobalTheory_IsSymplecticBasisOfType_swap
import Theorems.hex_9f.hex_b1.Thm_GlobalTheory_IsSymplecticBasis_swap
import Theorems.hex_90.hex_96.Thm_GlobalTheory_IsSymplecticFamily_swap
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_e1.hex_bb.Thm_GlobalTheory_KernelYoneda_exists_hom
import Theorems.hex_3c.hex_e6.Thm_GlobalTheory_MatchCoord_MeetsOpens_exists_hom
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_96.hex_17.Thm_GlobalTheory_ModFam_IsLev_push
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_fc.hex_0b.Thm_GlobalTheory_OneBasis_UnitGen_exists_hom
import Theorems.hex_bf.hex_d5.Thm_GlobalTheory_PairingFibre_exists_hom
import Theorems.hex_b9.hex_82.Thm_GlobalTheory_Published_AbelianDeRham_Rigid_crysToDR_bijective
import Theorems.hex_ba.hex_92.Thm_GlobalTheory_Published_AbelianDualCrystal_duality
import Theorems.hex_8c.hex_77.Thm_GlobalTheory_Published_AbelianDualCrystal_exists_crystal_pairing
import Theorems.hex_0d.hex_cd.Thm_GlobalTheory_Published_GrothendieckMessing_Canonical_crysToDR_bijective
import Theorems.hex_b6.hex_e6.Thm_GlobalTheory_Reg_LiftUnique_exists_hom
import Theorems.hex_b3.hex_78.Thm_GlobalTheory_RepUniq_exists_hom
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_df.hex_e1.Thm_GlobalTheory_SchemeHomsFromPoints_exists_hom
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_bd.hex_46.Thm_GlobalTheory_SecRingIso_exists_hom
import Theorems.hex_77.hex_a6.Thm_GlobalTheory_ShapePull_push_id
import Theorems.hex_43.hex_1b.Thm_GlobalTheory_SharpAdjoint_push_id
import Theorems.hex_9a.hex_e2.Thm_GlobalTheory_SharpFamRel_push_id
import Theorems.hex_b3.hex_85.Thm_GlobalTheory_SqZero_IsAway_swap
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_73.hex_af.Thm_GlobalTheory_TorsionSections_SecCond_push
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_de.hex_2c.Thm_GlobalTheory_TripleExt_exists_hom
import Theorems.hex_9b.hex_25.Thm_GlobalTheory_UU_FormalTorusPts_exists_hom
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_3f.hex_0b.Thm_GlobalTheory_UnifPoint_exists_hom
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_ff.hex_64.Thm_GlobalTheory_ZH_GradedCharts_exists_hom
import Theorems.hex_35.hex_69.Thm_GlobalTheory_ZH_IsoCone_exists_hom
import Theorems.hex_f3.hex_f9.Thm_GlobalTheory_ZH_RatModel_IsHom_comp_id
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.Cris GlobalTheory.DeRham
  GlobalTheory.Published
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.BirigidLift
variable {R R₀ : Type} [CommRing R] [CommRing R₀] {I : Ideal R} {κ : DividedPowers I} {π : R →+* R₀}
  {A B : Over (Sp R)} [GrpObj A] [GrpObj B] {A₀ B₀ : Over (Sp R₀)} [GrpObj A₀] [GrpObj B₀]
  {i : A₀.left ⟶ A.left} {j : B₀.left ⟶ B.left} {l : (A₀ ⊗ B₀).left ⟶ (A ⊗ B).left} {g g' : ℕ}
namespace GlobalTheory.BirigidLift
theorem _root_.solution (HG : GrothendieckMessing.At κ π) (HR : AbelianDeRham) (HD : DualAbelianScheme)
    (hA : IsAbelianScheme A) (hg : SmoothOfRelativeDimension g A.hom) (hB : IsAbelianScheme B)
    (hg' : SmoothOfRelativeDimension g' B.hom) (h : IsGrpPullback A₀ A (spMap π) i)
    (k : IsGrpPullback B₀ B (spMap π) j) (l₁ : l ≫ (fst A B).left = (fst A₀ B₀).left ≫ i)
    (l₂ : l ≫ (snd A B).left = (snd A₀ B₀).left ≫ j) (C : CupSquare κ (spMap π) (A₀ ⊗ B₀))
    {P₀ : LB (A₀ ⊗ B₀).left} (hP₀ : P₀.IsLB) (a₁ : IsAdditive P₀) (a₂ : IsAdditive (swap P₀))
    {φ₀ : Crys κ (spMap π) A₀ →ₗ[R] Crys κ (spMap π) B₀ →ₗ[R] R} (hφ₀ : IsCorrForm κ (spMap π) A₀ B₀ P₀ φ₀)
    (z : ∀ a ∈ liftFil κ h, ∀ b ∈ liftFil κ k, φ₀ a b = 0) :
    ∃ P : LB (A ⊗ B).left, P.IsLB ∧ IsAdditive P ∧ IsAdditive (swap P) ∧ LBIso (P.pull l) P₀ := by
  obtain ⟨D, _, Q, D₀, _, d, m, hD, gD, q, q', kd, m₁, m₂, q₀, q₀'⟩ := exists_dual_pair HD hA hg h
  obtain ⟨x₀, _, e₀⟩ := exists_hom q₀ q₀' hP₀ a₁ a₂
  obtain ⟨⟨ψ, hψ, -⟩, perf⟩ := AbelianDualCrystal.duality HR hA hg hD gD (q.isPerfect q')
  obtain ⟨ψ₀, hψ₀, eψ⟩ := AbelianDualCrystal.exists_crystal_pairing κ h kd m₁ m₂ q.isLB q₀.isLB
    ((cls_eq_iff q₀.isLB q₀.isLB).1 rfl) hψ
  have adj : ∀ a b, ψ₀ a (push κ (spMap π) x₀ b) = φ₀ a b := fun a b ↦ by
    have := hψ₀.adjoint C q₀.isLB hP₀ hφ₀ (𝟙 A₀) x₀ ((cls_eq_iff (pull_isLB q₀.isLB _) (pull_isLB hP₀ _)).1 <| by
      rw [cls_ev q₀.isLB, cls_ev hP₀, evc_of_cls q₀.isLB hP₀ e₀, Category.comp_id]) a b
    rwa [push_id] at this
  obtain ⟨x, ⟨_, ex⟩, -⟩ := HG.2.2 g' B₀ B j k hB hg' g D₀ D d kd hD gD x₀ fun b hb ↦ by
    refine ((perf ψ hψ).2.2 _).2 fun a ha ↦ ?_
    obtain ⟨a, rfl⟩ := (HG.1.crysToDR_bijective h hA hg).2 a
    rw [← eψ, adj]
    exact z a ha b hb
  have hP : (ev Q (fst A B) (snd A B ≫ x)).IsLB := pull_isLB q.isLB _
  obtain ⟨b₁, b₂⟩ := additive_ev q.isLB q.additive q'.additive x
  refine ⟨_, hP, b₁, b₂, (cls_eq_iff (pull_isLB hP _) hP₀).1 ?_⟩
  rw [cls_pull hP, cls_ev q.isLB, e₀]
  exact pull_evc_eq l₁ l₂ m₁ m₂ q.isLB q₀.isLB ex
end GlobalTheory.BirigidLift
