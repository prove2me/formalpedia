-- Prove2me | solution 1 for UpperTheory.Gal.KunnethLefschetz.G.presBC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T22:48:55.434187+00:00
-- url     : https://prove2.me/submissions/2cf0b663-9df8-42fd-8488-119b939f6d58

import Definitions.hex_f5.hex_bd.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_BlowOfBl
import Definitions.hex_c3.hex_71.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_PolynomialChartSpans_PresBC
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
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
import Theorems.hex_fe.hex_e8.Thm_GroundTheory_PAdicHodge_IsRegular_coe_basisOfIsAdmissible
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
open CategoryTheory Limits AlgebraicGeometry
namespace UpperTheory.Gal.KunnethLefschetz.G
private theorem presAlg {A B A' B' : CommRingCat.{0}} (f : A ⟶ B) (g : A ⟶ A') (g' : B ⟶ B') (f' : A' ⟶ B')
    (po : IsPushout f g g' f') {σ : Type} (u : σ → B) (S : Set (MvPolynomial σ A))
    (hs : Function.Surjective (MvPolynomial.eval₂Hom f.hom u))
    (hk : RingHom.ker (MvPolynomial.eval₂Hom f.hom u) = Ideal.span S) :
    Function.Surjective (MvPolynomial.eval₂Hom f'.hom fun s => g'.hom (u s)) ∧
      RingHom.ker (MvPolynomial.eval₂Hom f'.hom fun s => g'.hom (u s)) =
        Ideal.span (MvPolynomial.map g.hom '' S) := by
  classical
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = MvPolynomial.eval₂Hom f.hom u := ⟨_, rfl⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = MvPolynomial.eval₂Hom f'.hom (fun s => g'.hom (u s)) := ⟨_, rfl⟩
  obtain ⟨I, hI⟩ : ∃ I : Ideal (MvPolynomial σ A'), I = Ideal.span (MvPolynomial.map g.hom '' S) := ⟨_, rfl⟩
  rw [← hφ] at hs hk
  rw [← hΦ, ← hI]
  have hw : ∀ a, f'.hom (g.hom a) = g'.hom (f.hom a) := fun a => by
    have h := congrArg (fun k => k.hom a) po.w
    simpa using h.symm
  have key : Φ.comp (MvPolynomial.map g.hom) = g'.hom.comp φ := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [hΦ, hφ, hw]
    · intro s
      simp [hΦ, hφ]
  have key' : ∀ p, Φ (MvPolynomial.map g.hom p) = g'.hom (φ p) := fun p => by
    simpa using congrArg (fun k => k p) key
  have hle : Ideal.span S ≤ I.comap (MvPolynomial.map g.hom) :=
    Ideal.span_le.2 fun s hs' => by
      rw [hI]
      exact Ideal.subset_span ⟨s, hs', rfl⟩
  have hIΦ : ∀ x ∈ I, Φ x = 0 := by
    intro x hx
    have hle2 : I ≤ RingHom.ker Φ := by
      rw [hI]
      refine Ideal.span_le.2 ?_
      rintro _ ⟨s, hs', rfl⟩
      have hs0 : φ s = 0 := by
        have : s ∈ RingHom.ker φ := hk ▸ Ideal.subset_span hs'
        exact this
      show Φ _ = 0
      rw [key', hs0, map_zero]
    exact hle2 hx
  let ψ : MvPolynomial σ A →+* (MvPolynomial σ A' ⧸ I) := (Ideal.Quotient.mk I).comp (MvPolynomial.map g.hom)
  have hker : RingHom.ker φ ≤ RingHom.ker ψ := by
    intro x hx
    rw [hk] at hx
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hle hx)
  let r : B →+* (MvPolynomial σ A' ⧸ I) := RingHom.liftOfSurjective φ hs ⟨ψ, hker⟩
  have hr : ∀ p, r (φ p) = ψ p := fun p =>
    RingHom.liftOfRightInverse_comp_apply φ _ _ ⟨ψ, hker⟩ p
  let q : A' →+* (MvPolynomial σ A' ⧸ I) := (Ideal.Quotient.mk I).comp MvPolynomial.C
  have hrq : ∀ a, r (f.hom a) = q (g.hom a) := fun a => by
    have h1 : φ (MvPolynomial.C a) = f.hom a := by simp [hφ]
    rw [← h1, hr]
    simp [ψ, q]
  let d : B' ⟶ CommRingCat.of (MvPolynomial σ A' ⧸ I) :=
    po.desc (CommRingCat.ofHom r) (CommRingCat.ofHom q) (by
      ext a
      simpa using hrq a)
  have hd1 : ∀ b, d.hom (g'.hom b) = r b := fun b => by
    exact congrArg (fun k => k.hom b) (po.inl_desc (CommRingCat.ofHom r) (CommRingCat.ofHom q) (by
      ext a
      simpa using hrq a))
  have hd2 : ∀ a, d.hom (f'.hom a) = q a := fun a => by
    exact congrArg (fun k => k.hom a) (po.inr_desc (CommRingCat.ofHom r) (CommRingCat.ofHom q) (by
      ext a
      simpa using hrq a))
  let e : (MvPolynomial σ A' ⧸ I) →+* B' := Ideal.Quotient.lift I Φ hIΦ
  have he : ∀ x, e (Ideal.Quotient.mk I x) = Φ x := fun x => Ideal.Quotient.lift_mk I Φ hIΦ
  have hde : ∀ x, d.hom (e x) = x := by
    have h : d.hom.comp e = RingHom.id _ := by
      apply Ideal.Quotient.ringHom_ext
      apply MvPolynomial.ringHom_ext
      · intro a
        have h1 : Φ (MvPolynomial.C a) = f'.hom a := by simp [hΦ]
        simp only [RingHom.comp_apply, he, h1, hd2]
        simp [q]
      · intro s
        have h1 : Φ (MvPolynomial.X s) = g'.hom (u s) := by simp [hΦ]
        have h2 : φ (MvPolynomial.X s) = u s := by simp [hφ]
        simp only [RingHom.comp_apply, he, h1, hd1]
        rw [← h2, hr]
        simp [ψ]
    exact fun x => congrArg (fun k => k x) h
  have hed : d ≫ CommRingCat.ofHom e = 𝟙 B' := by
    apply po.hom_ext
    · ext b
      obtain ⟨p, rfl⟩ := hs b
      have h0 : e (ψ p) = g'.hom (φ p) := by
        show e (Ideal.Quotient.mk I _) = _
        rw [he, key']
      simp [hd1, hr, h0]
    · ext a
      have h0 : e (q a) = f'.hom a := by
        show e (Ideal.Quotient.mk I _) = _
        rw [he]
        simp [hΦ]
      simp [hd2, h0]
  have hed' : ∀ b, e (d.hom b) = b := fun b => by
    have h := congrArg (fun k => k.hom b) hed
    simpa using h
  refine ⟨fun b => ?_, ?_⟩
  · obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (d.hom b)
    exact ⟨p, by rw [← he, hp, hed']⟩
  · ext x
    rw [RingHom.mem_ker]
    constructor
    · intro hx
      have h0 : Ideal.Quotient.mk I x = 0 := by
        rw [← hde (Ideal.Quotient.mk I x), he, hx, map_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.1 h0
    · exact hIΦ x
end UpperTheory.Gal.KunnethLefschetz.G
end

set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
open UpperTheory UpperTheory.Gal UpperTheory.Gal.KunnethLefschetz UpperTheory.Gal.KunnethLefschetz.G
namespace UpperTheory.Gal.KunnethLefschetz.G
theorem _root_.solution : PresBC := by
  intro Y Z Y' Z' π π' a c H V C h hV hC hV' h' σ u S hs hk
  have hUY : c ⁻¹ᵁ C = c ⁻¹ᵁ C ⊓ π' ⁻¹ᵁ (a ⁻¹ᵁ V) := le_antisymm (le_inf le_rfl h') inf_le_left
  have po := (isIso_pushoutSection_iff H (US := V) (UT := a ⁻¹ᵁ V) (UX := C) le_rfl h hUY).1
    (isIso_pushoutSection_of_isAffineOpen H le_rfl h hUY hV hV' hC)
  have res := presAlg _ _ _ _ po u S hs hk
  have hcapp : (c.app C).hom = (c.appLE C (c ⁻¹ᵁ C) le_rfl).hom := by
    rw [Scheme.Hom.app_eq_appLE]
  have haapp : (a.app V).hom = (a.appLE V (a ⁻¹ᵁ V) le_rfl).hom := by
    rw [Scheme.Hom.app_eq_appLE]
  refine ⟨?_, ?_, ?_⟩
  · have hs1 : IsPullback ((c ⁻¹ᵁ C).ι ≫ π') (c ∣_ C) a (C.ι ≫ π) :=
      ((isPullback_morphismRestrict c C).paste_vert H).flip
    have hs2 : IsPullback (π'.resLE (a ⁻¹ᵁ V) (c ⁻¹ᵁ C) h' ≫ (a ⁻¹ᵁ V).ι) (c ∣_ C) a
        (π.resLE V C h ≫ V.ι) := by
      rw [Scheme.Hom.resLE_comp_ι, Scheme.Hom.resLE_comp_ι]
      exact hs1
    have hcomm : π'.resLE (a ⁻¹ᵁ V) (c ⁻¹ᵁ C) h' ≫ (a ∣_ V) = (c ∣_ C) ≫ π.resLE V C h := by
      rw [← cancel_mono V.ι]
      have e1 := (isPullback_morphismRestrict a V).w
      simp only [Category.assoc, e1, Scheme.Hom.resLE_comp_ι]
      exact hs2.w.trans (by simp)
    have hsq := IsPullback.of_right hs2 hcomm (isPullback_morphismRestrict a V).flip
    haveI : IsAffine (V : Scheme) := hV
    haveI : IsAffine (a ⁻¹ᵁ V : Scheme) := hV'
    haveI : IsAffine (C : Scheme) := hC
    exact IsAffine.of_isIso hsq.isoPullback.hom
  · rw [hcapp] at *
    exact res.1
  · rw [hcapp, haapp]
    exact res.2
end UpperTheory.Gal.KunnethLefschetz.G
