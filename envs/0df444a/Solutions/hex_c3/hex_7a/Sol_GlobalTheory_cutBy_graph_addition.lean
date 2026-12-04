-- Prove2me | solution 1 for GlobalTheory.cutBy_graph_addition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T11:58:33.337191+00:00
-- url     : https://prove2.me/submissions/53f00320-cc1b-417e-8733-4917e661bf53

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_b9.hex_40.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SectionsHaveFiniteDimension
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_45.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SectionsHaveFiniteDimensionInvarianceIsomorphism
import Definitions.hex_2e.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaSectionsVeryAmplePeriodic
import Definitions.hex_24.hex_91.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_MemSubringOfLocalInverse
import Definitions.hex_27.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_VampIsoOfSegreCoordinates
import Definitions.hex_57.hex_81.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AbelianVarietyCutOutBoundedDegreeTorsionStatement
import Definitions.hex_5e.hex_61.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SqIsPowGrp
import Definitions.hex_11.hex_18.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SectionsDimAdditionGraphPrincipalPolarisation
import Definitions.hex_78.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AdditionGraphThetaObjectCutOutBoundedDegree
import Theorems.hex_9d.hex_94.Thm_GlobalTheory_AddGraph_lab_add
import Theorems.hex_b3.hex_a6.Thm_GlobalTheory_AddGraph_red_surjective
import Theorems.hex_39.hex_34.Thm_GlobalTheory_AddGraph_modEq_of_red
import Theorems.hex_e4.hex_bb.Thm_GlobalTheory_AddGraph_square_data
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_AmpleLocal_Sc_pow
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_b1.hex_04.Thm_GlobalTheory_CechPic_cls_div
import Theorems.hex_a1.hex_d0.Thm_GlobalTheory_CechPic_cls_lbPow
import Theorems.hex_7f.hex_2a.Thm_GlobalTheory_CechPic_cls_linComb
import Theorems.hex_a1.hex_97.Thm_GlobalTheory_CechPic_cls_pull
import Theorems.hex_69.hex_74.Thm_GlobalTheory_CechPic_pull_comp
import Theorems.hex_01.hex_b8.Thm_GlobalTheory_CechPic_pull_id
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_42.hex_82.Thm_GlobalTheory_EndOnTorsion_IsLocus_add
import Theorems.hex_c6.hex_6e.Thm_GlobalTheory_GeomPointSections_PullRel_add
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_ca.hex_b9.Thm_GlobalTheory_HasQExpansion_pow
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_73.hex_dc.Thm_GlobalTheory_MulSplit_IsG_pow
import Theorems.hex_8b.hex_91.Thm_GlobalTheory_MultiHilbert_EventuallyPoly_add
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_a0.hex_f8.Thm_GlobalTheory_SquarePol_exists_square
import Theorems.hex_6e.hex_e4.Thm_GlobalTheory_T_abelianVariety_cut_out_bounded_degree_torsion
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_da.hex_85.Thm_GlobalTheory_VolBasic_Eff_add
import Theorems.hex_88.hex_7d.Thm_GlobalTheory_VolPoly_IsSec_add
import Theorems.hex_77.hex_f0.Thm_GlobalTheory_VolPoly_IsSec_pow
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_ca.hex_16.Thm_GlobalTheory_ZV_GraphSystem_exists_product_system
import Theorems.hex_80.hex_44.Thm_GlobalTheory_ZV_SegreSquare_vamp_iso_of_segre_coordinates
import Theorems.hex_77.hex_97.Thm_GlobalTheory_embSec_veryAmple_periodic
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_e4.hex_30.Thm_GlobalTheory_sectionsDim_additionGraph_principalPolarisation
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_51.hex_e3.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_div
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.ProjSpace.ptEquiv_mk
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
open GlobalTheory.ZV
noncomputable section
open GlobalTheory.AddGraph GlobalTheory.CechPic
namespace GlobalTheory
theorem _root_.solution : Out.Laws → Out.Laws2 → ∀ (g : ℕ) (J : Type) [Finite J] (Mat : J → Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ) (κ n : ℕ), n.Prime → Odd n → ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ (o : Type) [CommRing o] (b : TBase o ((n ^ j) ^ 2)), ∃ (Q : Polynomial ℚ) (d : ℕ), ∀ (K : Type) [Field K] [IsAlgClosed K] (β : o →+* K) (t : TObj g ((n ^ j) ^ 2) J b (spMap β)) σ (p : Ix g ((n ^ j) ^ 2) → Ix g ((n ^ j) ^ 2) → K) (M₂ : LB ((Over.mk (𝟙 (Sp K)) ⊗ t.A) ⊗ (Over.mk (𝟙 (Sp K)) ⊗ t.A)).left) (th₂ : Ix g ((n ^ j) ^ 2) × Ix g ((n ^ j) ^ 2) → M₂.Sec), M₂.IsLB → t.Emb (n ^ 2) (Over.mk (𝟙 _)) σ → (∀ (T : Type) [CommRing T] (x : Sp T ⟶ ((Over.mk (𝟙 (Sp K)) ⊗ t.A) ⊗ (Over.mk (𝟙 (Sp K)) ⊗ t.A)).left) (v₁ v₂ : _ → T), SecCoord _ σ (x ≫ (fst (Over.mk (𝟙 (Sp K)) ⊗ t.A) (Over.mk (𝟙 (Sp K)) ⊗ t.A)).left) v₁ → SecCoord _ σ (x ≫ (snd (Over.mk (𝟙 (Sp K)) ⊗ t.A) (Over.mk (𝟙 (Sp K)) ⊗ t.A)).left) v₂ → SecCoord M₂ th₂ x (fun i => v₁ i.1 * v₂ i.2)) → (∀ h, SecCoord _ σ (lift (𝟙 (Over.mk (𝟙 (Sp K)))) (t.lab h ^ n ^ j)).left (p h)) → CutBy (graphIdeal ((Over.mk (𝟙 (Sp K)) ⊗ t.A) ⊗ (Over.mk (𝟙 (Sp K)) ⊗ t.A)).hom M₂ th₂ (𝟙 _) _ σ (lift (toUnit _ ≫ (Over.homMk (𝟙 _) (by simp) : 𝟙_ (Over (Sp K)) ⟶ Over.mk (𝟙 (Sp K)))) ((fst (Over.mk (𝟙 (Sp K)) ⊗ t.A) (Over.mk (𝟙 (Sp K)) ⊗ t.A) ≫ snd _ t.A) * (snd (Over.mk (𝟙 (Sp K)) ⊗ t.A) (Over.mk (𝟙 (Sp K)) ⊗ t.A) ≫ snd _ t.A))).left) Q d (fun (h : Ix g ((n ^ j) ^ 2) × Ix g ((n ^ j) ^ 2)) i => p h.1 i.1.1 * p h.2 i.1.2 * p (h.1 + h.2) i.2) := by
  intro hL hL2 g J _ Mat κ n hn hodd
  have hn1 := hn.one_lt
  haveI : NeZero ((n ^ 2) ^ 2) := ⟨by positivity⟩
  obtain ⟨d, k₀, H⟩ := GlobalTheory.T.abelianVariety_cut_out_bounded_degree_torsion hL hL2 (2 * g) (2 * (n ^ 2) ^ 2)
    ((Ix g ((n ^ 2) ^ 2) × Ix g ((n ^ 2) ^ 2)) × Ix g ((n ^ 2) ^ 2))
  refine ⟨max 2 k₀, fun j hj o _ b => ?_⟩
  haveI : NeZero ((n ^ j) ^ 2) := ⟨by positivity⟩
  have hdiv : n ^ 2 ∣ n ^ j := pow_dvd_pow n (le_of_max_le_left hj)
  have hdiv' : (n ^ 2) ^ 2 ∣ (n ^ j) ^ 2 := pow_dvd_pow_of_dvd hdiv 2
  have hδ : 3 ^ g * ((n ^ 2) ^ 2) ^ (2 * g) ≤ (2 * (n ^ 2) ^ 2) ^ (2 * g) := by
    rw [mul_pow 2, pow_mul 2]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) g)
  obtain ⟨Q, HQ⟩ := H _ hδ ((Ix g ((n ^ j) ^ 2) × Ix g ((n ^ j) ^ 2)) × Ix g ((n ^ j) ^ 2))
    (Prod.map (Prod.map (red g hdiv') (red g hdiv')) (red g hdiv'))
    (((red_surjective g hdiv').prodMap (red_surjective g hdiv')).prodMap (red_surjective g hdiv'))
  refine ⟨Q, d, fun K _ _ β t σ p M₂ th₂ hM₂ hemb hseg hp => ?_⟩
  obtain ⟨hiso, hH, hva, hHiso, hper, -, hlab⟩ := GlobalTheory.embSec_veryAmple_periodic hL hL2 o g (n ^ j) J b K β t (n ^ 2) σ hodd.pow hdiv
    (hn.two_le.trans (Nat.le_self_pow two_ne_zero n)) hemb
  haveI := t.ab.comm
  haveI hπ : IsIso (snd (Over.mk (𝟙 (Sp K))) t.A) := by
    haveI : IsIso ((Over.forget _).map (snd (Over.mk (𝟙 (Sp K))) t.A)) := hiso
    exact isIso_of_reflects_iso _ (Over.forget _)
  have hZ : (fst (Over.mk (𝟙 (Sp K))) t.A).left = ((Over.mk (𝟙 (Sp K))) ⊗ t.A).hom := (Category.comp_id _).symm.trans (Over.w (fst (Over.mk (𝟙 (Sp K))) t.A))
  rw [hZ] at hva
  obtain ⟨hva₂, hiso₂, hper₂⟩ := GlobalTheory.ZV.SegreSquare.vamp_iso_of_segre_coordinates K _ ((Over.mk (𝟙 (Sp K))) ⊗ t.A) _ σ M₂ th₂ hH hM₂ hva hseg
  suffices key : ∀ add : ((Over.mk (𝟙 (Sp K))) ⊗ t.A) ⊗ ((Over.mk (𝟙 (Sp K))) ⊗ t.A) ⟶ (Over.mk (𝟙 (Sp K))) ⊗ t.A, add ≫ snd (Over.mk (𝟙 (Sp K))) t.A =
      (fst ((Over.mk (𝟙 (Sp K))) ⊗ t.A) ((Over.mk (𝟙 (Sp K))) ⊗ t.A) ≫ snd _ t.A) * (snd ((Over.mk (𝟙 (Sp K))) ⊗ t.A) ((Over.mk (𝟙 (Sp K))) ⊗ t.A) ≫ snd _ t.A) →
      CutBy (graphIdeal (((Over.mk (𝟙 (Sp K))) ⊗ t.A) ⊗ ((Over.mk (𝟙 (Sp K))) ⊗ t.A)).hom M₂ th₂ (𝟙 _) _ σ add.left) Q d
        (fun (h : Ix g ((n ^ j) ^ 2) × Ix g ((n ^ j) ^ 2)) i => p h.1 i.1.1 * p h.2 i.1.2 * p (h.1 + h.2) i.2) from
    key _ (lift_snd _ _)
  intro add hadd'
  obtain ⟨M, th, hM, hvaM, hisoM, hI, hco, hperM⟩ := GlobalTheory.ZV.GraphSystem.exists_product_system K _ _ _ _ _ _ _ _ M₂ _ th₂ σ (𝟙 _) add.left hM₂ hH hva₂ hva
    inferInstance (Category.id_comp _) (Over.w add)
  obtain ⟨P₂, e, h₁, h₂, hg, -⟩ := GlobalTheory.SquarePol.exists_square K t.pol
  have cH := (cls_eq_iff hH (pull_isLB (LB.isLB_linComb t.isLB _ _) _)).2 hHiso
  rw [cls_pull (LB.isLB_linComb t.isLB _ _), cls_lbPow t.isLB, map_nsmul] at cH
  have c₂ := (cls_eq_iff hM₂ (LB.isLB_linComb hH _ _)).2 hiso₂
  rw [cls_linComb hH, Fin.sum_univ_two, cH] at c₂
  have cM := (cls_eq_iff (LB.isLB_div hM (pull_isLB hM₂ _)) (pull_isLB hH _)).2 hisoM
  rw [cls_div hM (pull_isLB hM₂ _), cls_pull hM₂, cls_pull hH, pull_id, sub_eq_iff_eq_add', c₂, cH] at cM
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, map_nsmul, ← pull_comp, ← Over.comp_left, hadd'] at cM
  obtain ⟨E, hE, hsym, hH0, hpt, htor⟩ := @square_data K _ t.pol P₂ e h₁ h₂ ((Over.mk (𝟙 (Sp K))) ⊗ t.A) (snd (Over.mk (𝟙 (Sp K))) t.A) hπ ((n ^ 2) ^ 2) M hM cM
  rw [hI, ← hE]
  refine HQ K P₂ hg _ E M th (n ^ j) _ (fun h => lift (t.lab h.1 ^ n ^ j) (t.lab h.2 ^ n ^ j) ≫ e.inv) _ hM hsym
    (hE ▸ hvaM) (fun a a' haa => ?_) (fun m hm => ?_) ((le_of_max_le_right hj).trans (Nat.lt_pow_self hn1).le) ?_
    (htor _ _ (fun h => t.lab h ^ n ^ j) hlab) (fun h => ?_)
  · have e₁ := congrArg (fun z => z.1.1) haa
    have e₂ := congrArg (fun z => z.1.2) haa
    have e₃ := congrArg (fun z => z.2) haa
    exact hperM a a' (hper₂ _ _ (hper _ _ (modEq_of_red hdiv' e₁)) (hper _ _ (modEq_of_red hdiv' e₂)))
      (hper _ _ (modEq_of_red hdiv' e₃))
  · rw [hE, Nat.mul_assoc, ← mul_pow]
    exact hH0 m _ (GlobalTheory.sectionsDim_additionGraph_principalPolarisation hL hL2 K t.pol _ (Nat.one_le_iff_ne_zero.2 (NeZero.ne _)) m hm)
  · have u := (b.unit.map β).ne_zero
    rw [map_natCast, Nat.cast_pow] at u
    exact ne_zero_pow two_ne_zero u
  · have k : (lift (t.lab h.1 ^ n ^ j) (t.lab h.2 ^ n ^ j) ≫ e.inv).left ≫ E.inv =
        (lift (lift (𝟙 (Over.mk (𝟙 (Sp K)))) (t.lab h.1 ^ n ^ j)) (lift (𝟙 (Over.mk (𝟙 (Sp K)))) (t.lab h.2 ^ n ^ j))).left := by
      refine Eq.trans ?_ (hpt _ _)
      exact congrArg (fun z => (z ≫ e.inv).left ≫ E.inv) (congrArg₂ lift (lift_snd _ _).symm (lift_snd _ _).symm)
    refine k ▸ hco K _ (fun i => p h.1 i.1 * p h.2 i.2) (p (h.1 + h.2)) (hseg K _ _ _ ?_ ?_) ?_
    · rw [Category.comp_id, ← Over.comp_left, lift_fst]; exact hp _
    · rw [Category.comp_id, ← Over.comp_left, lift_snd]; exact hp _
    · have : lift (lift (𝟙 (Over.mk (𝟙 (Sp K)))) (t.lab h.1 ^ n ^ j)) (lift (𝟙 (Over.mk (𝟙 (Sp K)))) (t.lab h.2 ^ n ^ j)) ≫ add =
          lift (𝟙 (Over.mk (𝟙 (Sp K)))) (t.lab (h.1 + h.2) ^ n ^ j) := by
        rw [← cancel_mono (snd (Over.mk (𝟙 (Sp K))) t.A), Category.assoc, hadd', MonObj.comp_mul, lab_add, mul_pow]
        simp
      rw [← Over.comp_left, this]; exact hp _
end GlobalTheory
