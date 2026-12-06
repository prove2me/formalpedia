-- Prove2me | solution 1 for UpperTheory.Gal.KunnethLefschetz.G.blowE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T17:46:45.939809+00:00
-- url     : https://prove2.me/submissions/d8cf81eb-3179-482a-8022-14722bcbecc4

import Definitions.hex_76.hex_b3.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_PBData
import Definitions.hex_c3.hex_71.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_PolynomialChartSpans_PresBC
import Definitions.hex_28.hex_e1.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_PolynomialChartSpans_EtaleChart
import Theorems.hex_10.hex_a7.Thm_GroundTheory_Global_cycSub_apply
import Theorems.hex_2b.hex_db.Thm_GroundTheory_Global_normHom_apply
import Theorems.hex_49.hex_7e.Thm_GroundTheory_Global_piRep_apply
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_fa.hex_dc.Thm_GroundTheory_GroupCoh_restrictEnd_apply
import Theorems.hex_8c.hex_8a.Thm_GroundTheory_LocalField_Abstract_coe_conjHom
import Theorems.hex_e1.hex_3d.Thm_GroundTheory_LocalField_Abstract_cosetConj_mk
import Theorems.hex_52.hex_33.Thm_GroundTheory_LocalField_Abstract_limitConj_mk
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_83.hex_b3.Thm_GroundTheory_LocalField_StableFiltration_coe_smul_F
import Theorems.hex_e5.hex_3a.Thm_GroundTheory_LocalField_WeilGroup_coe_inertiaEquiv_apply
import Theorems.hex_49.hex_a4.Thm_GroundTheory_LocalField_WeilGroup_ext
import Theorems.hex_91.hex_9d.Thm_GroundTheory_LocalField_WeilGroup_toGal_mk
import Theorems.hex_25.hex_45.Thm_GroundTheory_LocalField_abelianRestrict_mk
import Theorems.hex_b2.hex_95.Thm_GroundTheory_LocalField_coe_conjUnits
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_54.hex_36.Thm_GroundTheory_LocalField_coe_integerAlgEquivOfAlgEquiv_apply
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_09.hex_a4.Thm_GroundTheory_LocalField_coe_smul_integerUnits
import Theorems.hex_21.hex_09.Thm_GroundTheory_LocalField_galoisEquivResidue_apply
import Theorems.hex_6e.hex_c4.Thm_GroundTheory_LocalField_herbrandPhiOrderIso_apply
import Theorems.hex_d7.hex_10.Thm_GroundTheory_LocalField_herbrandPhi_herbrandPsi
import Theorems.hex_a8.hex_04.Thm_GroundTheory_LocalField_herbrandPsi_herbrandPhi
import Theorems.hex_9c.hex_68.Thm_GroundTheory_LocalField_herbrandPsi_zero
import Theorems.hex_d9.hex_5d.Thm_GroundTheory_LocalField_integerToCompleted_apply
import Theorems.hex_2f.hex_0e.Thm_GroundTheory_LocalField_localClassFieldData_deg
import Theorems.hex_45.hex_73.Thm_GroundTheory_LocalField_localClassFieldData_val
import Theorems.hex_04.hex_b8.Thm_GroundTheory_LocalField_localClassFieldTheory_deg
import Theorems.hex_83.hex_4a.Thm_GroundTheory_LocalField_localClassFieldTheory_val
import Theorems.hex_41.hex_1c.Thm_GroundTheory_LocalField_lowerIndex_inv
import Theorems.hex_fe.hex_dd.Thm_GroundTheory_LocalField_lowerIndex_one
import Theorems.hex_cf.hex_63.Thm_GroundTheory_LocalField_lowerIndex_restrictScalars
import Theorems.hex_fe.hex_f8.Thm_GroundTheory_LocalField_maximalUnramifiedExtensionGaloisEquiv_apply
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_40.hex_4f.Thm_GroundTheory_LocalField_ramificationQuotientToUnits_mk
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_86.hex_6a.Thm_GroundTheory_LocalField_rootEval_C
import Theorems.hex_82.hex_ae.Thm_GroundTheory_LocalField_rootEval_X
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_54.hex_03.Thm_GroundTheory_LocalField_upperRamificationGroup_herbrandPhi
import Theorems.hex_d8.hex_72.Thm_GroundTheory_LocalField_upperRamificationGroup_zero
import Theorems.hex_09.hex_45.Thm_GroundTheory_PAdicHodge_IsAdicSum_add
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_PAdicHodge_IsAdicSum_congr
import Theorems.hex_fe.hex_e8.Thm_GroundTheory_PAdicHodge_IsRegular_coe_basisOfIsAdmissible
import Theorems.hex_4b.hex_8e.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_add
import Theorems.hex_ee.hex_2c.Thm_GroundTheory_PAdicHodge_Moves_inv
import Theorems.hex_8f.hex_b8.Thm_GroundTheory_PAdicHodge_NormTower_Fam_one_val
import Theorems.hex_93.hex_69.Thm_GroundTheory_PAdicHodge_NormTower_Fam_zero_val
import Theorems.hex_7e.hex_26.Thm_GroundTheory_PAdicHodge_NormTower_N_one
import Theorems.hex_4e.hex_a8.Thm_GroundTheory_PAdicHodge_NormTower_N_zero
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_b9.hex_be.Thm_GroundTheory_PAdicHodge_coe_toInvariantRing
import Theorems.hex_42.hex_12.Thm_GroundTheory_PAdicHodge_normTrace_zero
import Theorems.hex_8c.hex_ba.Thm_GroundTheory_PAdicHodge_nrm_eq_zero
import Theorems.hex_3e.hex_d6.Thm_GroundTheory_PAdicHodge_nrm_neg
import Theorems.hex_37.hex_38.Thm_GroundTheory_PAdicHodge_nrm_one
import Theorems.hex_7c.hex_36.Thm_GroundTheory_PAdicHodge_nrm_zero
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
import Theorems.hex_b4.hex_89.Thm_P2M_GroundTheory_PAdicHodge_WittTilt_teichLift___5f5b1ec71a65
import Theorems.hex_3a.hex_ed.Thm_P2M_GroundTheory_PAdicHodge_normTraceF__apply_b99e2e848285
import Theorems.hex_ad.hex_46.Thm_P2M_GroundTheory_PAdicHodge_normTrace__apply_81a03c79b867
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c
import Theorems.hex_f5.hex_6c.Thm_P2M_UpperTheory_Reformulated_B_MinpolyProductMap_map_minpoly_eq_prod__9725ff92c9ad
import Theorems.hex_53.hex_fa.Thm_P2M_UpperTheory_Reformulated_B_Qe30_transfer_of_comp_subtype__a00e7277f14f
import Theorems.hex_55.hex_d6.Thm_P2M_UpperTheory_Reformulated_B_Qp1_exists_limit_of_approx__0e8cc604b966
import Theorems.hex_37.hex_96.Thm_P2M_UpperTheory_Reformulated_B_RamificationLowerIndex_ramificationIndex_mul_lowerIndex_restrictNormalHom__56df8d42432e
import Theorems.hex_b2.hex_2c.Thm_P2M_UpperTheory_Reformulated_B_Ydb5_existsUnique_fixedPoint__f2868b5b329d
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_dd.hex_f5.Thm_UpperTheory_Gal_KunnethLefschetz_G_presBC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.cycSub_apply
attribute [local simp] GroundTheory.Global.normHom_apply
attribute [local simp] GroundTheory.Global.piRep_apply
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.GroupCoh.restrictEnd_apply
attribute [local simp] GroundTheory.LocalField.Abstract.coe_conjHom
attribute [local simp] GroundTheory.LocalField.Abstract.cosetConj_mk
attribute [local simp] GroundTheory.LocalField.Abstract.limitConj_mk
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom
attribute [local simp] GroundTheory.LocalField.StableFiltration.coe_smul_F
attribute [local simp] GroundTheory.LocalField.WeilGroup.coe_inertiaEquiv_apply
attribute [local simp] GroundTheory.LocalField.WeilGroup.toGal_mk
attribute [local simp] GroundTheory.LocalField.abelianRestrict_mk
attribute [local simp] GroundTheory.LocalField.coe_conjUnits
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.coe_integerAlgEquivOfAlgEquiv_apply
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.coe_smul_integerUnits
attribute [local simp] GroundTheory.LocalField.galoisEquivResidue_apply
attribute [local simp] GroundTheory.LocalField.herbrandPhiOrderIso_apply
attribute [local simp] GroundTheory.LocalField.herbrandPhi_herbrandPsi
attribute [local simp] GroundTheory.LocalField.herbrandPsi_herbrandPhi
attribute [local simp] GroundTheory.LocalField.herbrandPsi_zero
attribute [local simp] GroundTheory.LocalField.integerToCompleted_apply
attribute [local simp] GroundTheory.LocalField.localClassFieldData_deg
attribute [local simp] GroundTheory.LocalField.localClassFieldData_val
attribute [local simp] GroundTheory.LocalField.localClassFieldTheory_deg
attribute [local simp] GroundTheory.LocalField.localClassFieldTheory_val
attribute [local simp] GroundTheory.LocalField.lowerIndex_inv
attribute [local simp] GroundTheory.LocalField.lowerIndex_one
attribute [local simp] GroundTheory.LocalField.lowerIndex_restrictScalars
attribute [local simp] GroundTheory.LocalField.maximalUnramifiedExtensionGaloisEquiv_apply
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.ramificationQuotientToUnits_mk
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.rootEval_C
attribute [local simp] GroundTheory.LocalField.rootEval_X
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply
attribute [local simp] GroundTheory.LocalField.upperRamificationGroup_herbrandPhi
attribute [local simp] GroundTheory.LocalField.upperRamificationGroup_zero
attribute [local simp] GroundTheory.PAdicHodge.IsRegular.coe_basisOfIsAdmissible
attribute [local simp] GroundTheory.PAdicHodge.NormTower.Fam.one_val
attribute [local simp] GroundTheory.PAdicHodge.NormTower.Fam.zero_val
attribute [local simp] GroundTheory.PAdicHodge.NormTower.N_one
attribute [local simp] GroundTheory.PAdicHodge.NormTower.N_zero
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] GroundTheory.PAdicHodge.coe_toInvariantRing
attribute [local simp] GroundTheory.PAdicHodge.normTrace_zero
attribute [local simp] GroundTheory.PAdicHodge.nrm_eq_zero
attribute [local simp] GroundTheory.PAdicHodge.nrm_neg
attribute [local simp] GroundTheory.PAdicHodge.nrm_one
attribute [local simp] GroundTheory.PAdicHodge.nrm_zero
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
attribute [local simp] P2M_GroundTheory_PAdicHodge_WittTilt_teichLift___5f5b1ec71a65
attribute [local simp] P2M_GroundTheory_PAdicHodge_normTraceF__apply_b99e2e848285
attribute [local simp] P2M_GroundTheory_PAdicHodge_normTrace__apply_81a03c79b867
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


section
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial CrystallineSemistableComparison CrystallineSemistableComparison.Onto
namespace UpperTheory.Gal.KunnethLefschetz.G
private theorem stdC (A : Type) [CommRing A] (D : ℕ) :
    (MvPolynomial.C : A →+* MvPolynomial (Fin D) A).IsStandardSmoothOfRelativeDimension D := by
  let P₀ : Algebra.Presentation A (MvPolynomial (Fin D) A) (Fin D) Empty :=
    { __ := Algebra.Generators.mvPolynomial A (Fin D)
      relation := Empty.elim
      span_range_relation_eq_ker := by
        rw [Algebra.Generators.ker_mvPolynomial]
        simp }
  let P₁ : Algebra.PreSubmersivePresentation A (MvPolynomial (Fin D) A) (Fin D) Empty :=
    { __ := P₀
      map := Empty.elim
      map_inj := fun a => a.elim }
  let P₂ : Algebra.SubmersivePresentation A (MvPolynomial (Fin D) A) (Fin D) Empty :=
    { __ := P₁
      jacobian_isUnit := by
        rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det]
        simp }
  have : Algebra.IsStandardSmoothOfRelativeDimension D A (MvPolynomial (Fin D) A) :=
    P₂.isStandardSmoothOfRelativeDimension (by simp [Algebra.Presentation.dimension])
  exact (RingHom.isStandardSmoothOfRelativeDimension_algebraMap D).2 this
private theorem etale_quot {A E R : Type} [CommRing A] [CommRing E] [CommRing R] {D : ℕ}
    (p : A →+* E) (q : E →+* R) (s : Fin D → E) (hφ : (eval₂Hom p s).Etale)
    (surj : Function.Surjective q) (ker : RingHom.ker q = Ideal.span (Set.range s)) :
    (q.comp p).Etale := by
  obtain ⟨φ, hφd⟩ : ∃ φ : MvPolynomial (Fin D) A →+* E, φ = eval₂Hom p s := ⟨_, rfl⟩
  obtain ⟨σ, hσd⟩ : ∃ σ : MvPolynomial (Fin D) A →+* A, σ = eval₂Hom (RingHom.id A) (fun _ => 0) := ⟨_, rfl⟩
  rw [← hφd] at hφ
  have φC : ∀ x, φ (MvPolynomial.C x) = p x := fun x => by rw [hφd, eval₂Hom_C]
  have φX : ∀ k, φ (X k) = s k := fun k => by rw [hφd, eval₂Hom_X']
  have σC : ∀ x, σ (MvPolynomial.C x) = x := fun x => by rw [hσd, eval₂Hom_C]; rfl
  have σX : ∀ k, σ (X k) = 0 := fun k => by rw [hσd, eval₂Hom_X']
  have qs : ∀ k, q (s k) = 0 := fun k => by
    have : s k ∈ RingHom.ker q := by rw [ker]; exact Ideal.subset_span ⟨k, rfl⟩
    exact RingHom.mem_ker.1 this
  have hcomm : (q.comp p).comp σ = q.comp φ := by
    refine MvPolynomial.ringHom_ext (fun x => ?_) (fun k => ?_)
    · simp only [RingHom.comp_apply, σC, φC]
    · simp only [RingHom.comp_apply, σX, φX, qs, map_zero]
  have exi : ∀ (Q : Type) [CommRing Q] (a : A →+* Q) (b : E →+* Q),
      a.comp σ = b.comp φ → ∃ r : R →+* Q, r.comp (q.comp p) = a ∧ r.comp q = b := by
    intro Q _ a b h
    have hb : ∀ x, b (φ x) = a (σ x) := fun x => (RingHom.congr_fun h x).symm
    have hle : RingHom.ker q ≤ RingHom.ker b := by
      rw [ker]
      refine Ideal.span_le.2 ?_
      rintro _ ⟨k, rfl⟩
      simp only [SetLike.mem_coe, RingHom.mem_ker]
      rw [← φX, hb, σX, map_zero]
    have lf : ∀ x, q.liftOfSurjective surj ⟨b, hle⟩ (q x) = b x :=
      fun x => RingHom.liftOfSurjective_comp_apply q surj ⟨b, hle⟩ x
    refine ⟨q.liftOfSurjective surj ⟨b, hle⟩, ?_, ?_⟩
    · refine RingHom.ext fun x => ?_
      rw [RingHom.comp_apply, RingHom.comp_apply, lf, ← φC, hb, σC]
    · exact RingHom.ext fun x => by rw [RingHom.comp_apply, lf]
  have uni : ∀ (Q : Type) [CommRing Q] (u v : R →+* Q), u.comp q = v.comp q → u = v := by
    intro Q _ u v h
    refine RingHom.ext fun x => ?_
    obtain ⟨w, rfl⟩ := surj x
    exact RingHom.congr_fun h w
  have hsq : CommRingCat.ofHom σ ≫ CommRingCat.ofHom (q.comp p) = CommRingCat.ofHom φ ≫ CommRingCat.ofHom q := by
    rw [← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, hcomm]
  have hpo : IsPushout (CommRingCat.ofHom σ) (CommRingCat.ofHom φ) (CommRingCat.ofHom (q.comp p))
      (CommRingCat.ofHom q) := by
    have ex' : ∀ t : PushoutCocone (CommRingCat.ofHom σ) (CommRingCat.ofHom φ),
        ∃ r : R →+* t.pt, r.comp (q.comp p) = t.inl.hom ∧ r.comp q = t.inr.hom := fun t =>
      exi t.pt t.inl.hom t.inr.hom (congrArg CommRingCat.Hom.hom t.condition)
    refine ⟨⟨hsq⟩, ⟨PushoutCocone.IsColimit.mk _
      (fun t => CommRingCat.ofHom (Classical.choose (ex' t))) ?_ ?_ ?_⟩⟩
    · intro t
      exact CommRingCat.hom_ext (Classical.choose_spec (ex' t)).1
    · intro t
      exact CommRingCat.hom_ext (Classical.choose_spec (ex' t)).2
    · intro t m h1 h2
      refine CommRingCat.hom_ext (uni t.pt m.hom _ ?_)
      exact (congrArg CommRingCat.Hom.hom h2).trans (Classical.choose_spec (ex' t)).2.symm
  have hst : (RingHom.toMorphismProperty @RingHom.Etale).IsStableUnderCobaseChange :=
    RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.2 RingHom.Etale.isStableUnderBaseChange
  exact (RingHom.toMorphismProperty @RingHom.Etale).of_isPushout hpo hφ
private theorem etale_iter {K E : Type} [CommRing K] [CommRing E] (s : K →+* E) {n D : ℕ}
    (x : Fin n → E) (t : Fin D → E) (h : (eval₂Hom s (Sum.elim x t)).Etale) :
    (eval₂Hom (eval₂Hom s x) t).Etale := by
  let e : MvPolynomial (Fin D) (MvPolynomial (Fin n) K) ≃+* MvPolynomial (Fin n ⊕ Fin D) K :=
    ((MvPolynomial.sumAlgEquiv K (Fin D) (Fin n)).symm.trans
      (MvPolynomial.renameEquiv K (Equiv.sumComm (Fin D) (Fin n)))).toRingEquiv
  have key : eval₂Hom (eval₂Hom s x) t = (eval₂Hom s (Sum.elim x t)).comp e.toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun k => ?_)
    · induction a using MvPolynomial.induction_on with
      | C c => simp [e]
      | add a b ha hb => simp_all
      | mul_X a i ha => simp_all [e]
    · simp [e]
  rw [key]
  exact RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.of_bijective e.bijective) h
private theorem std_etale {K E : Type} [CommRing K] [CommRing E] {n D : ℕ}
    (p : MvPolynomial (Fin n) K →+* E) (y : Fin D → E) (h : (eval₂Hom p y).Etale) :
    (p.comp MvPolynomial.C).IsStandardSmoothOfRelativeDimension (D + n) := by
  have h0 := (RingHom.etale_iff_isStandardSmoothOfRelativeDimension_zero.1 h).comp (stdC _ D)
  rw [MvPolynomial.eval₂Hom_comp_C, Nat.zero_add] at h0
  exact h0.comp (stdC K n)
private theorem std_etale0 {K E : Type} [CommRing K] [CommRing E] {n : ℕ}
    (p : MvPolynomial (Fin n) K →+* E) (h : p.Etale) :
    (p.comp MvPolynomial.C).IsStandardSmoothOfRelativeDimension n := by
  have h0 := (RingHom.etale_iff_isStandardSmoothOfRelativeDimension_zero.1 h).comp (stdC K n)
  rwa [Nat.zero_add] at h0
private theorem std_pres {R B : Type} [CommRing R] [CommRing B] (f : R →+* B) {d : ℕ} (u : Fin (d + 1) → B) (k : Fin (d + 1))
    (S : Set (MvPolynomial (Fin (d + 1)) R)) (surj : Function.Surjective (eval₂Hom f u))
    (ker : RingHom.ker (eval₂Hom f u) = Ideal.span S) (hk : (X k - 1 : MvPolynomial (Fin (d + 1)) R) ∈ S)
    (hS : ∀ s ∈ S, s = X k - 1 ∨ s = 0) : f.IsStandardSmoothOfRelativeDimension d := by
  obtain ⟨h, hd⟩ : ∃ h : MvPolynomial (Fin (d + 1)) R →+* MvPolynomial (Fin d) R,
    h = eval₂Hom MvPolynomial.C (k.insertNth 1 X) := ⟨_, rfl⟩
  obtain ⟨g, gd⟩ : ∃ g : MvPolynomial (Fin d) R →+* B, g = eval₂Hom f (fun m => u (k.succAbove m)) := ⟨_, rfl⟩
  obtain ⟨ι, ιd⟩ : ∃ ι : MvPolynomial (Fin d) R →+* MvPolynomial (Fin (d + 1)) R,
    ι = eval₂Hom MvPolynomial.C (fun m => X (k.succAbove m)) := ⟨_, rfl⟩
  have hX : h (X k) = 1 := by rw [hd, eval₂Hom_X', Fin.insertNth_apply_same]
  have hXs : ∀ m, h (X (k.succAbove m)) = X m := fun m => by rw [hd, eval₂Hom_X', Fin.insertNth_apply_succAbove]
  have hC : ∀ a, h (MvPolynomial.C a) = MvPolynomial.C a := fun a => by rw [hd, eval₂Hom_C]
  have gC : ∀ a, g (MvPolynomial.C a) = f a := fun a => by rw [gd, eval₂Hom_C]
  have gX : ∀ m, g (X m) = u (k.succAbove m) := fun m => by rw [gd, eval₂Hom_X']
  have uk : u k = 1 := by
    have : (X k - 1 : MvPolynomial (Fin (d + 1)) R) ∈ RingHom.ker (eval₂Hom f u) := by
      rw [ker]; exact Ideal.subset_span hk
    have := RingHom.mem_ker.1 this
    rw [map_sub, map_one, eval₂Hom_X'] at this
    exact sub_eq_zero.1 this
  have gh : g.comp h = eval₂Hom f u := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun m => ?_)
    · rw [RingHom.comp_apply, hC, gC, eval₂Hom_C]
    · rw [RingHom.comp_apply, eval₂Hom_X']
      rcases Fin.eq_self_or_eq_succAbove k m with rfl | ⟨m, rfl⟩
      · rw [hX, map_one, uk]
      · rw [hXs, gX]
  have hι : h.comp ι = RingHom.id _ := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun m => ?_)
    · simp [ιd, hC]
    · simp [ιd, hXs]
  have gι : (eval₂Hom f u).comp ι = g := by rw [← gh, RingHom.comp_assoc, hι, RingHom.comp_id]
  have hker : RingHom.ker (eval₂Hom f u) ≤ RingHom.ker h := by
    rw [ker]
    refine Ideal.span_le.2 fun s hs => ?_
    rcases hS s hs with rfl | rfl
    · simp [RingHom.mem_ker, hX]
    · simp
  have bij : Function.Bijective g := by
    refine ⟨(injective_iff_map_eq_zero g).2 fun a ha => ?_, fun b => ?_⟩
    · have h1 : ι a ∈ RingHom.ker (eval₂Hom f u) := by
        rw [RingHom.mem_ker]
        have := RingHom.congr_fun gι a
        rw [RingHom.comp_apply] at this
        rw [this, ha]
      have h2 := RingHom.mem_ker.1 (hker h1)
      have h3 := RingHom.congr_fun hι a
      rw [RingHom.comp_apply] at h3
      rw [h2] at h3
      exact h3.symm
    · obtain ⟨w, rfl⟩ := surj b
      exact ⟨h w, by rw [← RingHom.comp_apply, gh]⟩
  have e : f = (RingEquiv.ofBijective g bij).toRingHom.comp MvPolynomial.C := by
    ext a
    simp [gC]
  rw [e]
  exact RingHom.isStandardSmoothOfRelativeDimension_respectsIso.1 _ _ (stdC R d)
private theorem etale_chart {A E B : Type} [CommRing A] [CommRing E] [CommRing B] {D : ℕ}
    (p : A →+* E) (ψ : E →+* B) (s : Fin D → E) (y : Fin D → B) (j : Fin D)
    (hφ : (eval₂Hom p s).Etale)
    (surj : Function.Surjective (eval₂Hom ψ y))
    (ker : RingHom.ker (eval₂Hom ψ y) = Ideal.span (insert (X j - 1 : MvPolynomial (Fin D) E)
      (Set.range fun k => MvPolynomial.C (s k) - MvPolynomial.C (s j) * X k))) :
    (eval₂Hom (ψ.comp p) (Function.update y j (ψ (s j)))).Etale := by
  classical
  obtain ⟨φ, hφd⟩ : ∃ φ : MvPolynomial (Fin D) A →+* E, φ = eval₂Hom p s := ⟨_, rfl⟩
  obtain ⟨f, hfd⟩ : ∃ f : MvPolynomial (Fin D) E →+* B, f = eval₂Hom ψ y := ⟨_, rfl⟩
  obtain ⟨g, hgd⟩ : ∃ g : MvPolynomial (Fin D) A →+* B,
    g = eval₂Hom (ψ.comp p) (Function.update y j (ψ (s j))) := ⟨_, rfl⟩
  obtain ⟨σ, hσd⟩ : ∃ σ : MvPolynomial (Fin D) A →+* MvPolynomial (Fin D) A,
    σ = eval₂Hom MvPolynomial.C (fun k => if k = j then X j else X k * X j) := ⟨_, rfl⟩
  rw [← hφd] at hφ
  rw [← hfd] at surj ker
  rw [← hgd]
  have φC : ∀ x, φ (MvPolynomial.C x) = p x := fun x => by rw [hφd, eval₂Hom_C]
  have φX : ∀ k, φ (X k) = s k := fun k => by rw [hφd, eval₂Hom_X']
  have fC : ∀ x, f (MvPolynomial.C x) = ψ x := fun x => by rw [hfd, eval₂Hom_C]
  have fX : ∀ k, f (X k) = y k := fun k => by rw [hfd, eval₂Hom_X']
  have gC : ∀ x, g (MvPolynomial.C x) = ψ (p x) := fun x => by rw [hgd, eval₂Hom_C]; rfl
  have gX : ∀ k, k ≠ j → g (X k) = y k := fun k hk => by
    rw [hgd, eval₂Hom_X', Function.update_of_ne hk]
  have gXj : g (X j) = ψ (s j) := by rw [hgd, eval₂Hom_X', Function.update_self]
  have σC : ∀ x, σ (MvPolynomial.C x) = MvPolynomial.C x := fun x => by rw [hσd, eval₂Hom_C]
  have σX : ∀ k, k ≠ j → σ (X k) = X k * X j := fun k hk => by
    rw [hσd, eval₂Hom_X', if_neg hk]
  have σXj : σ (X j) = X j := by rw [hσd, eval₂Hom_X', if_pos rfl]
  have mem1 : (X j - 1 : MvPolynomial (Fin D) E) ∈ RingHom.ker f := by
    rw [ker]; exact Ideal.subset_span (Set.mem_insert _ _)
  have mem2 : ∀ k, (MvPolynomial.C (s k) - MvPolynomial.C (s j) * X k : MvPolynomial (Fin D) E) ∈
      RingHom.ker f := fun k => by
    rw [ker]; exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨k, rfl⟩)
  have hyj : y j = 1 := by
    have := RingHom.mem_ker.1 mem1
    rw [map_sub, map_one, fX] at this
    exact sub_eq_zero.1 this
  have hsk : ∀ k, ψ (s k) = ψ (s j) * y k := fun k => by
    have := RingHom.mem_ker.1 (mem2 k)
    rw [map_sub, map_mul, fC, fC, fX] at this
    exact sub_eq_zero.1 this
  have hcomm : g.comp σ = ψ.comp φ := by
    refine MvPolynomial.ringHom_ext (fun x => ?_) (fun k => ?_)
    · simp only [RingHom.comp_apply, σC, gC, φC]
    · simp only [RingHom.comp_apply, φX]
      by_cases hk : k = j
      · subst hk; rw [σXj, gXj]
      · rw [σX k hk, map_mul, gX k hk, gXj, hsk k, mul_comm]
  have exi : ∀ (Q : Type) [CommRing Q] (a : MvPolynomial (Fin D) A →+* Q) (b : E →+* Q),
      a.comp σ = b.comp φ → ∃ r : B →+* Q, r.comp g = a ∧ r.comp ψ = b := by
    intro Q _ a b h
    have hb : ∀ x, b (φ x) = a (σ x) := fun x => (RingHom.congr_fun h x).symm
    obtain ⟨r', hr'⟩ : ∃ r' : MvPolynomial (Fin D) E →+* Q,
      r' = eval₂Hom b (Function.update (fun k => a (X k)) j 1) := ⟨_, rfl⟩
    have r'C : ∀ x, r' (MvPolynomial.C x) = b x := fun x => by rw [hr', eval₂Hom_C]
    have r'X : ∀ k, k ≠ j → r' (X k) = a (X k) := fun k hk => by
      rw [hr', eval₂Hom_X', Function.update_of_ne hk]
    have r'Xj : r' (X j) = 1 := by rw [hr', eval₂Hom_X', Function.update_self]
    have bs : ∀ k, b (s k) = a (σ (X k)) := fun k => by rw [← hb, φX]
    have hle : RingHom.ker f ≤ RingHom.ker r' := by
      rw [ker]
      refine Ideal.span_le.2 ?_
      rintro _ (rfl | ⟨k, rfl⟩)
      · simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_one, r'Xj, sub_self]
      · simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_mul, r'C]
        by_cases hk : k = j
        · subst hk; rw [r'Xj, mul_one, sub_self]
        · rw [r'X k hk, bs k, bs j, σX k hk, σXj, map_mul, mul_comm, sub_self]
    refine ⟨f.liftOfSurjective surj ⟨r', hle⟩, ?_, ?_⟩
    · have lf : ∀ x, f.liftOfSurjective surj ⟨r', hle⟩ (f x) = r' x :=
        fun x => RingHom.liftOfSurjective_comp_apply f surj ⟨r', hle⟩ x
      refine MvPolynomial.ringHom_ext (fun x => ?_) (fun k => ?_)
      · rw [RingHom.comp_apply, gC, ← fC, lf, r'C, ← φC, hb, σC]
      · rw [RingHom.comp_apply]
        by_cases hk : k = j
        · subst hk; rw [gXj, ← fC, lf, r'C, bs, σXj]
        · rw [gX k hk, ← fX, lf, r'X k hk]
    · refine RingHom.ext fun x => ?_
      rw [RingHom.comp_apply, ← fC, RingHom.liftOfSurjective_comp_apply f surj ⟨r', hle⟩, r'C]
  have uni : ∀ (Q : Type) [CommRing Q] (u v : B →+* Q),
      u.comp g = v.comp g → u.comp ψ = v.comp ψ → u = v := by
    intro Q _ u v h1 h2
    have h3 : u.comp f = v.comp f := by
      refine MvPolynomial.ringHom_ext (fun x => ?_) (fun k => ?_)
      · simpa only [RingHom.comp_apply, fC] using RingHom.congr_fun h2 x
      · rw [RingHom.comp_apply, RingHom.comp_apply, fX]
        by_cases hk : k = j
        · subst hk; rw [hyj, map_one, map_one]
        · simpa only [RingHom.comp_apply, gX k hk] using RingHom.congr_fun h1 (X k)
    refine RingHom.ext fun x => ?_
    obtain ⟨w, rfl⟩ := surj x
    exact RingHom.congr_fun h3 w
  have hsq : CommRingCat.ofHom σ ≫ CommRingCat.ofHom g = CommRingCat.ofHom φ ≫ CommRingCat.ofHom ψ := by
    rw [← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, hcomm]
  have hpo : IsPushout (CommRingCat.ofHom σ) (CommRingCat.ofHom φ) (CommRingCat.ofHom g)
      (CommRingCat.ofHom ψ) := by
    have ex' : ∀ t : PushoutCocone (CommRingCat.ofHom σ) (CommRingCat.ofHom φ),
        ∃ r : B →+* t.pt, r.comp g = t.inl.hom ∧ r.comp ψ = t.inr.hom := fun t =>
      exi t.pt t.inl.hom t.inr.hom (congrArg CommRingCat.Hom.hom t.condition)
    refine ⟨⟨hsq⟩, ⟨PushoutCocone.IsColimit.mk _
      (fun t => CommRingCat.ofHom (Classical.choose (ex' t))) ?_ ?_ ?_⟩⟩
    · intro t
      exact CommRingCat.hom_ext (Classical.choose_spec (ex' t)).1
    · intro t
      exact CommRingCat.hom_ext (Classical.choose_spec (ex' t)).2
    · intro t m h1 h2
      refine CommRingCat.hom_ext (uni t.pt m.hom _ ?_ ?_)
      · exact (congrArg CommRingCat.Hom.hom h1).trans (Classical.choose_spec (ex' t)).1.symm
      · exact (congrArg CommRingCat.Hom.hom h2).trans (Classical.choose_spec (ex' t)).2.symm
  have hst : (RingHom.toMorphismProperty @RingHom.Etale).IsStableUnderCobaseChange :=
    RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.2 RingHom.Etale.isStableUnderBaseChange
  exact (RingHom.toMorphismProperty @RingHom.Etale).of_isPushout hpo hφ
private theorem ofPts {X Y : Scheme.{0}} (f : X ⟶ Y) (n : ℕ)
    (H : ∀ x : X, ∃ O : X.Opens, x ∈ O ∧ SmoothOfRelativeDimension n (O.ι ≫ f)) :
    SmoothOfRelativeDimension n f := by
  have hL : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{0} n) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
      (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n))
  choose O hx hO using H
  refine (IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := @SmoothOfRelativeDimension n) O ?_).2 hO
  exact top_le_iff.1 fun x _ => TopologicalSpace.Opens.mem_iSup.2 ⟨x, hx x⟩
private theorem chart {X Y : Scheme.{0}} (f : X ⟶ Y) (n : ℕ) {U : Y.Opens} {V : X.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (e : V ≤ f ⁻¹ᵁ U)
    (h : RingHom.IsStandardSmoothOfRelativeDimension n (f.appLE U V e).hom) :
    SmoothOfRelativeDimension n (V.ι ≫ f) := by
  have : IsAffine U.toScheme := hU
  have : IsAffine V.toScheme := hV
  have hr := RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := n)
  have h1 : SmoothOfRelativeDimension n (f.resLE U V e) := by
    rw [HasRingHomProperty.iff_of_isAffine (P := @SmoothOfRelativeDimension n)]
    exact ((RingHom.locally_respectsIso hr).arrow_mk_iso_iff (arrowResLEAppIso f U V e)).mpr
      (RingHom.locally_of hr _ h)
  have h2 : SmoothOfRelativeDimension (n + 0) (f.resLE U V e ≫ U.ι) := inferInstance
  rw [Scheme.Hom.resLE_comp_ι] at h2
  exact h2
private theorem dim_unique {X Y : Scheme.{0}} (f : X ⟶ Y) {a b : ℕ} (x : X)
    (ha : SmoothOfRelativeDimension a f) (hb : SmoothOfRelativeDimension b f) : a = b := by
  obtain ⟨U, hU, V, hV, hx, e, h⟩ := ha.exists_isStandardSmoothOfRelativeDimension x
  have hl : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension b) (f.appLE U V e).hom :=
    HasRingHomProperty.appLE (@SmoothOfRelativeDimension b) f hb ⟨U, hU⟩ ⟨V, hV⟩ e
  obtain ⟨s, hs, hl⟩ := hl
  haveI : Nonempty V := ⟨⟨x, hx⟩⟩
  obtain ⟨m, hm⟩ := Ideal.exists_maximal Γ(X, V)
  obtain ⟨t, ht, htm⟩ : ∃ t ∈ s, t ∉ m := by
    by_contra hc
    push_neg at hc
    exact hm.ne_top (top_le_iff.1 (hs ▸ Ideal.span_le.2 hc))
  have h1 := hl t ht
  have h0 : (algebraMap Γ(X, V) (Localization.Away t)).IsStandardSmoothOfRelativeDimension 0 :=
    RingHom.isStandardSmoothOfRelativeDimension_holdsForLocalizationAway _ t
  have h2 := h0.comp h
  rw [Nat.zero_add] at h2
  haveI : Nontrivial (Localization.Away t) := by
    letI := Ideal.Quotient.field m
    have hu : IsUnit (Ideal.Quotient.mk m t) :=
      isUnit_iff_ne_zero.2 (by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem])
    exact RingHom.domain_nontrivial (IsLocalization.Away.lift (S := Localization.Away t) t hu)
  letI := ((algebraMap Γ(X, V) (Localization.Away t)).comp (f.appLE U V e).hom).toAlgebra
  haveI ia : Algebra.IsStandardSmoothOfRelativeDimension a Γ(Y, U) (Localization.Away t) := h2
  haveI ib : Algebra.IsStandardSmoothOfRelativeDimension b Γ(Y, U) (Localization.Away t) := h1
  have ra := Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential (R := Γ(Y, U)) (S := Localization.Away t) a
  have rb := Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential (R := Γ(Y, U)) (S := Localization.Away t) b
  exact Nat.cast_injective (R := Cardinal) (ra.symm.trans rb)
section Charts
variable {K : Type} [CommRing K]
private theorem strV_comp {X X' : Scheme.{0}} (f : X ⟶ X') (q : X' ⟶ Spec (CommRingCat.of K)) (V' : X'.Opens)
    (V : X.Opens) (e : V ≤ f ⁻¹ᵁ V') : Pb.strV (f ≫ q) V = (f.appLE V' V e).hom.comp (Pb.strV q V') := by
  have h := Scheme.Hom.appLE_comp_appLE f q ⊤ V' V le_top e
  unfold Pb.strV
  rw [← h]
  rfl
private theorem sm_of_strV {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K)) (V : X.Opens) (hV : IsAffineOpen V) (n : ℕ)
    (h : (Pb.strV q V).IsStandardSmoothOfRelativeDimension n) : SmoothOfRelativeDimension n (V.ι ≫ q) := by
  refine chart q n (isAffineOpen_top _) hV le_top ?_
  have e : (q.appLE ⊤ V le_top).hom =
      (Pb.strV q V).comp (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.toRingHom := by
    refine RingHom.ext fun a => ?_
    have h2 : (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom
        ((Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv a) = a :=
      (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.symm_apply_apply a
    simp [Pb.strV, h2]
  rw [e]
  exact RingHom.isStandardSmoothOfRelativeDimension_respectsIso.2 _ _ h
variable {W Z Y : Scheme.{0}} (p : Z ⟶ Spec (CommRingCat.of K)) (i : W ⟶ Z) (π : Y ⟶ Z) {D : ℕ} {V : Z.Opens}
private theorem chartZ (c : CrystallineSemistableComparison.Onto.BChart p i π D V) : SmoothOfRelativeDimension (D + c.n) (V.ι ≫ p) := by
  refine sm_of_strV p V c.affine _ ?_
  have h := std_etale (eval₂Hom (Pb.strV p V) c.x) c.t (etale_iter _ _ _ c.etale)
  rwa [eval₂Hom_comp_C] at h
private theorem chartY (c : CrystallineSemistableComparison.Onto.BChart p i π D V) (k : Fin D) :
    SmoothOfRelativeDimension (D + c.n) ((c.C k).ι ≫ π ≫ p) := by
  refine sm_of_strV _ _ (c.C_aff k) _ ?_
  have h1 := etale_chart (eval₂Hom (Pb.strV p V) c.x) (π.appLE V (c.C k) (c.C_le k)).hom c.t (c.u k) k
    (etale_iter _ _ _ c.etale) (c.surj k) (c.rel k)
  have h := std_etale _ _ h1
  rw [RingHom.comp_assoc, eval₂Hom_comp_C, ← strV_comp π p V _ (c.C_le k)] at h
  exact h
private theorem chartT {T : Scheme.{0}} [IsClosedImmersion i] {d : ℕ} (c : CrystallineSemistableComparison.Onto.BChart p i π (d + 1) V) (k : Fin (d + 1))
    (j : T ⟶ Y) (r : T ⟶ W) (hpb : IsPullback j r π i) :
    SmoothOfRelativeDimension (d + c.n) ((j ⁻¹ᵁ c.C k).ι ≫ j ≫ π ≫ p) := by
  have hVi : IsAffineOpen (i ⁻¹ᵁ V) := c.affine.preimage i
  have h' : j ⁻¹ᵁ c.C k ≤ r ⁻¹ᵁ (i ⁻¹ᵁ V) := by
    intro y hy
    have h1 : π (j y) ∈ V := c.C_le k hy
    have e : π (j y) = i (r y) := by
      have := congr($(hpb.w) y)
      simpa only [Scheme.Hom.comp_apply] using this
    change i (r y) ∈ V
    rwa [← e]
  obtain ⟨hA, hs, hker⟩ := presBC π r i j hpb V (c.C k) (c.C_le k) c.affine (c.C_aff k) hVi h' (Fin (d + 1)) (c.u k) _
    (c.surj k) (c.rel k)
  have ht : ∀ m, (i.app V).hom (c.t m) = 0 := fun m => by
    have : c.t m ∈ RingHom.ker (i.app V).hom := by
      rw [c.ker]
      exact Ideal.subset_span ⟨m, rfl⟩
    exact RingHom.mem_ker.1 this
  have hstd : (r.appLE (i ⁻¹ᵁ V) (j ⁻¹ᵁ c.C k) h').hom.IsStandardSmoothOfRelativeDimension d := by
    refine std_pres _ _ k _ hs hker ⟨X k - 1, Set.mem_insert _ _, by simp⟩ ?_
    rintro _ ⟨s, (rfl | ⟨m, rfl⟩), rfl⟩
    · left
      simp
    · right
      simp [ht]
  have hq : ((i.app V).hom.comp (eval₂Hom (Pb.strV p V) c.x)).Etale :=
    etale_quot _ _ c.t (etale_iter _ _ _ c.etale) (i.app_surjective V c.affine) c.ker
  have hW := std_etale0 _ hq
  rw [RingHom.comp_assoc, eval₂Hom_comp_C] at hW
  have hW' : (Pb.strV (i ≫ p) (i ⁻¹ᵁ V)).IsStandardSmoothOfRelativeDimension c.n := by
    rw [strV_comp i p V _ le_rfl, Scheme.Hom.appLE_eq_app]
    exact hW
  have hc := hstd.comp hW'
  rw [← strV_comp r (i ≫ p) (i ⁻¹ᵁ V) _ h'] at hc
  have hm := sm_of_strV _ _ hA _ hc
  have hw : j ≫ π ≫ p = r ≫ i ≫ p := by rw [← Category.assoc, hpb.w, Category.assoc]
  rw [hw]
  exact hm
end Charts
end UpperTheory.Gal.KunnethLefschetz.G
end
end

set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open UpperTheory UpperTheory.Gal UpperTheory.Gal.KunnethLefschetz UpperTheory.Gal.KunnethLefschetz.G
namespace UpperTheory.Gal.KunnethLefschetz.G
theorem _root_.solution : BlowE := by
  intro K _ W Z Y T p i π D d e hB hsm hpr j r hpb
  obtain ⟨B⟩ := hB
  haveI := B.closed
  have hcl : IsClosedImmersion j := MorphismProperty.of_isPullback (P := @IsClosedImmersion) hpb.flip B.closed
  have hr : IsProper r := MorphismProperty.of_isPullback (P := @IsProper) hpb hpr
  have find : ∀ y : Y, π y ∈ Set.range i → ∃ (α : B.ι) (k : Fin (d + 1)), y ∈ (B.c α).C k ∧ π y ∈ B.V α := by
    rintro y ⟨w, hw⟩
    have h1 : w ∈ i ⁻¹ᵁ (⨆ α, B.V α) := B.cover (show w ∈ (⊤ : W.Opens) from trivial)
    obtain ⟨α, hα⟩ := TopologicalSpace.Opens.mem_iSup.1 (show i w ∈ ⨆ α, B.V α from h1)
    have h2 : π y ∈ B.V α := hw ▸ hα
    obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.1 ((B.c α).C_cover (show y ∈ π ⁻¹ᵁ B.V α from h2))
    exact ⟨α, k, hk, h2⟩
  have dimE : ∀ (α : B.ι) (z : Z), z ∈ B.V α → (B.c α).n = e := by
    intro α z hz
    have h1 := chartZ p i π (B.c α)
    have h2 : SmoothOfRelativeDimension (0 + (e + (d + 1))) ((B.V α).ι ≫ p) := inferInstance
    have := dim_unique ((B.V α).ι ≫ p) (⟨z, hz⟩ : (B.V α : Scheme.{0})) h1 h2
    omega
  refine ⟨⟨hcl, ?_, ?_⟩, hr⟩
  · refine ofPts _ _ fun y => ?_
    by_cases hy : π y ∈ B.U
    · refine ⟨π ⁻¹ᵁ B.U, hy, ?_⟩
      haveI := B.iso
      have h0 : SmoothOfRelativeDimension (0 + (0 + (e + (d + 1)))) ((π ∣_ B.U) ≫ B.U.ι ≫ p) := inferInstance
      rw [Nat.zero_add, Nat.zero_add, ← Category.assoc, morphismRestrict_ι, Category.assoc] at h0
      exact h0
    · have hrange : π y ∈ Set.range i := by
        by_contra h
        apply hy
        change π y ∈ (B.U : Set Z)
        rw [B.U_eq]
        exact h
      obtain ⟨α, k, hk, hv⟩ := find y hrange
      refine ⟨_, hk, ?_⟩
      have h1 := chartY p i π (B.c α) k
      rw [dimE α _ hv] at h1
      have he : d + 1 + e = e + d + 1 := by omega
      rw [he] at h1
      exact h1
  · refine ofPts _ _ fun t => ?_
    have hrange : π (j t) ∈ Set.range i := ⟨r t, by
      have := congr($(hpb.w) t)
      simpa only [Scheme.Hom.comp_apply] using this.symm⟩
    obtain ⟨α, k, hk, hv⟩ := find (j t) hrange
    refine ⟨j ⁻¹ᵁ (B.c α).C k, hk, ?_⟩
    have h1 := chartT p i π (B.c α) k j r hpb
    rw [dimE α _ hv, Nat.add_comm] at h1
    exact h1
end UpperTheory.Gal.KunnethLefschetz.G
