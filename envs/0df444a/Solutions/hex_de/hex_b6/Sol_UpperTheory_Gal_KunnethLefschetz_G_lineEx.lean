-- Prove2me | solution 1 for UpperTheory.Gal.KunnethLefschetz.G.lineEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T22:54:09.488909+00:00
-- url     : https://prove2.me/submissions/07a6b841-7646-45c8-b5e7-49217a4dbbd2

import Mathlib
import Definitions.hex_f5.hex_bd.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_BlowOfBl
import Definitions.hex_92.hex_1e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_PolynomialChartSpans_LineEx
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
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_PAdicHodge_IsAdicSum_congr
import Theorems.hex_fe.hex_e8.Thm_GroundTheory_PAdicHodge_IsRegular_coe_basisOfIsAdmissible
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
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry CrystallineSemistableComparison TopologicalSpace
namespace UpperTheory.Gal.KunnethLefschetz.G
private lemma flat_nzd {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (h : φ.Flat) {a : A}
    (ha : a ∈ nonZeroDivisors A) : φ a ∈ nonZeroDivisors B := by
  algebraize [φ]
  have hr := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := B) ha
  rw [mem_nonZeroDivisors_iff_right]
  intro y hy
  apply hr
  change a • y = a • 0
  rw [Algebra.smul_def, Algebra.smul_def, mul_zero, mul_comm]
  exact hy
private lemma reg_flat {X Z : Scheme.{0}} (φ : X ⟶ Z) [Flat φ] {b : Γ(Z, ⊤)} (hb : Reg b) :
    Reg (φ.appTop.hom b) := by
  intro x
  have h := flat_nzd (φ.stalkMap x).hom (Flat.stalkMap φ x) (hb (φ x))
  have e := Scheme.Hom.germ_stalkMap_apply φ ⊤ x trivial b
  rw [e] at h
  exact h
private lemma reg_of_affine {X : Scheme.{0}} [IsAffine X] {b : Γ(X, ⊤)} (hb : b ∈ nonZeroDivisors Γ(X, ⊤)) :
    Reg b := by
  intro x
  have hU : IsAffineOpen (⊤ : X.Opens) := isAffineOpen_top X
  let x' : (⊤ : X.Opens) := ⟨x, trivial⟩
  let _ := X.presheaf.algebra_section_stalk x'
  have hl := hU.isLocalization_stalk x'
  have hf : (X.presheaf.germ ⊤ x trivial).hom.Flat :=
    IsLocalization.flat (X.presheaf.stalk x'.1) (hU.primeIdealOf x').asIdeal.primeCompl
  exact flat_nzd _ hf hb
private lemma reg_cancel {X : Scheme.{0}} {b : Γ(X, ⊤)} (hb : Reg b) (O : X.Opens) (z : Γ(X, O))
    (h : z * (X.presheaf.map (homOfLE le_top : O ⟶ ⊤).op).hom b = 0) : z = 0 := by
  refine TopCat.Presheaf.section_ext X.sheaf O z 0 fun x hx => ?_
  have h1 := congrArg (X.presheaf.germ O x hx).hom h
  rw [map_mul, map_zero] at h1
  have h2 : (X.presheaf.germ O x hx).hom ((X.presheaf.map (homOfLE le_top : O ⟶ ⊤).op).hom b) = (X.presheaf.germ ⊤ x trivial).hom b :=
    X.presheaf.germ_res_apply _ _ _ _
  rw [h2] at h1
  rw [map_zero]
  exact (mem_nonZeroDivisors_iff_right.1 (hb x)) _ h1
private lemma glue_div {X : Scheme.{0}} (a b : Γ(X, ⊤)) (hb : Reg b)
    (h : ∀ x : X, ∃ (O : X.Opens) (w : Γ(O, ⊤)), x ∈ O ∧ O.ι.appTop.hom a = w * O.ι.appTop.hom b) :
    ∃ w : Γ(X, ⊤), a = w * b := by
  choose O w hx hw using h
  have res' (U : X.Opens) : U.ι.appTop ≫ U.topIso.hom = X.presheaf.map (homOfLE le_top : U ⟶ ⊤).op :=
    (X.presheaf.map_comp _ _).symm.trans rfl
  have res (U : X.Opens) (c : Γ(X, ⊤)) : U.topIso.hom.hom (U.ι.appTop.hom c) = (X.presheaf.map (homOfLE le_top : U ⟶ ⊤).op).hom c :=
    congrArg (fun f => f.hom c) (res' U)
  let W (x : X) : Γ(X, O x) := (O x).topIso.hom.hom (w x)
  have hW (x : X) : (X.presheaf.map (homOfLE le_top : O x ⟶ ⊤).op).hom a = W x * (X.presheaf.map (homOfLE le_top : O x ⟶ ⊤).op).hom b := by
    rw [← res, ← res, hw, map_mul]
  have rr {A B C : X.Opens} (h₁ : C ≤ B) (h₂ : B ≤ A) (t : Γ(X, A)) :
      (X.presheaf.map (homOfLE h₁).op).hom ((X.presheaf.map (homOfLE h₂).op).hom t) = (X.presheaf.map (homOfLE (h₁.trans h₂)).op).hom t := by
    rw [← CommRingCat.comp_apply, ← Functor.map_comp]
    rfl
  have hcomp (x y : X) : (X.presheaf.map (homOfLE inf_le_left : O x ⊓ O y ⟶ O x).op).hom (W x) = (X.presheaf.map (homOfLE inf_le_right : O x ⊓ O y ⟶ O y).op).hom (W y) := by
    refine sub_eq_zero.1 (reg_cancel hb (O x ⊓ O y) _ ?_)
    have e1 := congrArg (X.presheaf.map (homOfLE inf_le_left : O x ⊓ O y ⟶ O x).op).hom (hW x)
    have e2 := congrArg (X.presheaf.map (homOfLE inf_le_right : O x ⊓ O y ⟶ O y).op).hom (hW y)
    rw [map_mul, rr] at e1 e2
    rw [rr] at e1 e2
    rw [sub_mul, ← e1, ← e2, sub_self]
  obtain ⟨c, hc⟩ : ∃ c : Γ(X, ⊤), ∀ x, (X.presheaf.map (homOfLE le_top : O x ⟶ ⊤).op).hom c = W x := by
    obtain ⟨c, hc, -⟩ := X.sheaf.existsUnique_gluing' O ⊤ (fun x => homOfLE le_top)
      (fun x _ => Opens.mem_iSup.2 ⟨x, hx x⟩) W hcomp
    exact ⟨c, hc⟩
  refine ⟨c, ?_⟩
  refine TopCat.Presheaf.section_ext X.sheaf ⊤ _ _ fun x _ => ?_
  have h1 := hW x
  rw [← hc x, ← map_mul] at h1
  have h2 := congrArg (X.presheaf.germ (O x) x (hx x)).hom h1
  rw [X.presheaf.germ_res_apply, X.presheaf.germ_res_apply] at h2
  exact h2
private lemma appTop_comp {X Y Z : Scheme.{0}} (g : X ⟶ Y) (a : Y ⟶ Z) (s : Γ(Z, ⊤)) :
    (g ≫ a).appTop.hom s = g.appTop.hom (a.appTop.hom s) := by
  rw [Scheme.Hom.comp_appTop]
  rfl
private lemma topIso_res {Y : Scheme.{0}} {W U : Y.Opens} (h : W ≤ U) (s : Γ(Y, U)) :
    (Y.homOfLE h).appTop.hom (U.topIso.inv.hom s) = W.topIso.inv.hom ((Y.presheaf.map (homOfLE h).op).hom s) := by
  have e : U.topIso.inv ≫ (Y.homOfLE h).appTop = Y.presheaf.map (homOfLE h).op ≫ W.topIso.inv := by
    rw [Scheme.homOfLE_appTop]
    exact (Y.presheaf.map_comp _ _).symm.trans (Eq.trans rfl (Y.presheaf.map_comp (homOfLE h).op (eqToIso W.ι_image_top.symm).op.inv))
  exact congrArg (fun t => t.hom s) e
private lemma sigma_section {I : Type} (V : I → Scheme.{0}) (s : ∀ i, Γ(V i, ⊤)) :
    ∃ s0 : Γ(∐ V, ⊤), ∀ i, (Sigma.ι V i).appTop.hom s0 = s i := by
  let R : CommRingCat.{0} := CommRingCat.of (Polynomial ℤ)
  let φ (i : I) : R ⟶ Γ(V i, ⊤) := CommRingCat.ofHom (Polynomial.eval₂RingHom (Int.castRingHom _) (s i))
  let m (i : I) : V i ⟶ Spec R := (V i).toSpecΓ ≫ Spec.map (φ i)
  refine ⟨(Sigma.desc m).appTop.hom ((Scheme.ΓSpecIso R).inv.hom Polynomial.X), fun i => ?_⟩
  rw [← appTop_comp, Sigma.ι_desc]
  have e : m i = (V i).toSpecΓ ≫ Spec.map (φ i) := rfl
  rw [e, appTop_comp]
  have h1 : (Spec.map (φ i)).appTop.hom ((Scheme.ΓSpecIso R).inv.hom Polynomial.X) = (Scheme.ΓSpecIso _).inv.hom ((φ i).hom Polynomial.X) :=
    (congrArg (fun t => t.hom Polynomial.X) (Scheme.ΓSpecIso_inv_naturality (φ i))).symm
  rw [h1, Scheme.toSpecΓ_appTop]
  have h2 : (φ i).hom Polynomial.X = s i := Polynomial.eval₂_X _ _
  rw [h2]
  exact congrArg (fun t => t.hom (s i)) (Scheme.ΓSpecIso _).inv_hom_id
private lemma reg_sigma {I : Type} (V : I → Scheme.{0}) (s0 : Γ(∐ V, ⊤))
    (h : ∀ i, Reg ((Sigma.ι V i).appTop.hom s0)) : Reg s0 := by
  intro x
  obtain ⟨⟨i, p⟩, rfl⟩ := (sigmaMk V).surjective x
  rw [sigmaMk_mk]
  have hi := h i p
  have e := Scheme.Hom.germ_stalkMap_apply (Sigma.ι V i) ⊤ p trivial s0
  rw [mem_nonZeroDivisors_iff_right]
  intro y hy
  have h1 := congrArg ((Sigma.ι V i).stalkMap p).hom hy
  rw [map_mul, map_zero] at h1
  have h2 : ((Sigma.ι V i).stalkMap p).hom y * (V i).presheaf.germ ⊤ p trivial ((Sigma.ι V i).appTop.hom s0) = 0 := by
    rw [← h1]
    congr 1
    exact e.symm
  have h3 := mem_nonZeroDivisors_iff_right.1 hi _ h2
  exact (ConcreteCategory.bijective_of_isIso ((Sigma.ι V i).stalkMap p)).1 (h3.trans (map_zero _).symm)
private lemma local_div {Y : Scheme.{0}} {I : Type} (U : I → Y.Opens) (s : ∀ i, Γ(Y, U i))
    (hdiv : ∀ i i' y, y ∈ U i → y ∈ U i' → ∃ (W : Y.Opens) (h : W ≤ U i) (h' : W ≤ U i') (c : Γ(Y, W)), y ∈ W ∧
      (Y.presheaf.map (homOfLE h).op).hom (s i) = c * (Y.presheaf.map (homOfLE h').op).hom (s i'))
    {s0 : Γ(∐ fun i => (U i : Scheme.{0}), ⊤)}
    (hs0 : ∀ i, (Sigma.ι (fun i => (U i : Scheme.{0})) i).appTop.hom s0 = (U i).topIso.inv.hom (s i))
    {X : Scheme.{0}} (a b : X ⟶ ∐ fun i => (U i : Scheme.{0}))
    (hab : a ≫ Sigma.desc (fun i => (U i).ι) = b ≫ Sigma.desc (fun i => (U i).ι)) (x : X) :
    ∃ (O : X.Opens) (w : Γ(O, ⊤)), x ∈ O ∧ O.ι.appTop.hom (a.appTop.hom s0) = w * O.ι.appTop.hom (b.appTop.hom s0) := by
  let F : (∐ fun i => (U i : Scheme.{0})) ⟶ Y := Sigma.desc (fun i => (U i).ι)
  have hF (i) : Sigma.ι (fun i => (U i : Scheme.{0})) i ≫ F = (U i).ι := Sigma.ι_desc _ _
  obtain ⟨⟨i, p⟩, hp⟩ := (sigmaMk fun i => (U i : Scheme.{0})).surjective (a x)
  obtain ⟨⟨i', p'⟩, hp'⟩ := (sigmaMk fun i => (U i : Scheme.{0})).surjective (b x)
  rw [sigmaMk_mk] at hp hp'
  have hy : (a ≫ F) x = p.1 := by
    rw [Scheme.Hom.comp_apply, ← hp, ← Scheme.Hom.comp_apply, hF]
    rfl
  have hy' : (a ≫ F) x = p'.1 := by
    have : a ≫ F = b ≫ F := hab
    rw [this, Scheme.Hom.comp_apply, ← hp', ← Scheme.Hom.comp_apply, hF]
    rfl
  obtain ⟨W, h, h', c, hyW, hc⟩ := hdiv i i' ((a ≫ F) x) (hy ▸ p.2) (hy' ▸ p'.2)
  let ρ : (W : Scheme.{0}) ⟶ _ := Y.homOfLE h ≫ Sigma.ι (fun i => (U i : Scheme.{0})) i
  let ρ' : (W : Scheme.{0}) ⟶ _ := Y.homOfLE h' ≫ Sigma.ι (fun i => (U i : Scheme.{0})) i'
  have hρ : ρ ≫ F = W.ι := by simp only [ρ, Category.assoc, hF, Scheme.homOfLE_ι]
  have hρ' : ρ' ≫ F = W.ι := by simp only [ρ', Category.assoc, hF, Scheme.homOfLE_ι]
  have hq : Y.homOfLE h ⟨_, hyW⟩ = p := Subtype.ext ((Scheme.homOfLE_apply h ⟨_, hyW⟩).trans hy)
  have hq' : Y.homOfLE h' ⟨_, hyW⟩ = p' := Subtype.ext ((Scheme.homOfLE_apply h' ⟨_, hyW⟩).trans hy')
  have hr : a x ∈ Set.range ρ := ⟨⟨_, hyW⟩, (Scheme.Hom.comp_apply _ _ _).trans ((congrArg _ hq).trans hp)⟩
  have hr' : b x ∈ Set.range ρ' := ⟨⟨_, hyW⟩, (Scheme.Hom.comp_apply _ _ _).trans ((congrArg _ hq').trans hp')⟩
  let O : X.Opens := a ⁻¹ᵁ ρ.opensRange ⊓ b ⁻¹ᵁ ρ'.opensRange
  have e1 : Set.range (O.ι ≫ a) ⊆ Set.range ρ := by
    rintro _ ⟨t, rfl⟩
    exact t.2.1
  have e2 : Set.range (O.ι ≫ b) ⊆ Set.range ρ' := by
    rintro _ ⟨t, rfl⟩
    exact t.2.2
  let m := IsOpenImmersion.lift ρ (O.ι ≫ a) e1
  let m' := IsOpenImmersion.lift ρ' (O.ι ≫ b) e2
  have hm : m ≫ ρ = O.ι ≫ a := IsOpenImmersion.lift_fac _ _ _
  have hm' : m' ≫ ρ' = O.ι ≫ b := IsOpenImmersion.lift_fac _ _ _
  have hmm : m = m' := by
    have e3 : m ≫ W.ι = m' ≫ W.ι := calc
      m ≫ W.ι = (m ≫ ρ) ≫ F := by rw [Category.assoc, hρ]
      _ = (m' ≫ ρ') ≫ F := by
        rw [hm, hm', Category.assoc, Category.assoc]
        exact congrArg (O.ι ≫ ·) hab
      _ = m' ≫ W.ι := by rw [Category.assoc, hρ']
    exact (cancel_mono W.ι).1 e3
  have t1 : ρ.appTop.hom s0 = W.topIso.inv.hom ((Y.presheaf.map (homOfLE h).op).hom (s i)) := by
    rw [appTop_comp, hs0, topIso_res]
  have t2 : ρ'.appTop.hom s0 = W.topIso.inv.hom ((Y.presheaf.map (homOfLE h').op).hom (s i')) := by
    rw [appTop_comp, hs0, topIso_res]
  refine ⟨O, m.appTop.hom (W.topIso.inv.hom c), ⟨hr, hr'⟩, ?_⟩
  have u1 : O.ι.appTop.hom (a.appTop.hom s0) = m.appTop.hom (ρ.appTop.hom s0) := by
    rw [← appTop_comp, ← appTop_comp, hm]
  have u2 : O.ι.appTop.hom (b.appTop.hom s0) = m.appTop.hom (ρ'.appTop.hom s0) := by
    rw [hmm, ← appTop_comp, ← appTop_comp, hm']
  rw [u1, u2, t1, t2, hc, map_mul, map_mul]
private lemma reg_cancel_top {X : Scheme.{0}} {b : Γ(X, ⊤)} (hb : Reg b) (z : Γ(X, ⊤)) (h : z * b = 0) : z = 0 := by
  refine reg_cancel hb ⊤ z ?_
  have e : X.presheaf.map (homOfLE le_top : (⊤ : X.Opens) ⟶ ⊤).op = 𝟙 _ := X.presheaf.map_id _
  rw [e]
  exact h
private lemma nzd_topIso {Y : Scheme.{0}} {V : Y.Opens} {s : Γ(Y, V)} (hs : s ∈ nonZeroDivisors Γ(Y, V)) :
    V.topIso.inv.hom s ∈ nonZeroDivisors Γ(V, ⊤) := by
  rw [mem_nonZeroDivisors_iff_right]
  intro y hy
  have h1 := congrArg V.topIso.hom.hom hy
  rw [map_mul, map_zero] at h1
  have h2 : V.topIso.hom.hom (V.topIso.inv.hom s) = s := congrArg (fun t => t.hom s) V.topIso.inv_hom_id
  rw [h2] at h1
  have h3 := mem_nonZeroDivisors_iff_right.1 hs _ h1
  have h4 : V.topIso.inv.hom (V.topIso.hom.hom y) = y := congrArg (fun t => t.hom y) V.topIso.hom_inv_id
  rw [← h4, h3, map_zero]
private lemma ker_div {Y T : Scheme.{0}} (j : T ⟶ Y) [IsClosedImmersion j] {V V' : Y.Opens} {s : Γ(Y, V)} {s' : Γ(Y, V')}
    (hV : IsAffineOpen V) (hV' : IsAffineOpen V') (hk : RingHom.ker (j.app V).hom = Ideal.span {s})
    (hk' : RingHom.ker (j.app V').hom = Ideal.span {s'}) (y : Y) (hy : y ∈ V) (hy' : y ∈ V') :
    ∃ (W : Y.Opens) (h : W ≤ V) (h' : W ≤ V') (c : Γ(Y, W)), y ∈ W ∧
      (Y.presheaf.map (homOfLE h).op).hom s = c * (Y.presheaf.map (homOfLE h').op).hom s' := by
  obtain ⟨W, hWa, hyW, hle⟩ := exists_isAffineOpen_mem_and_subset (X := Y) (U := V ⊓ V') (x := y) ⟨hy, hy'⟩
  have h : W ≤ V := fun x hx => (hle hx).1
  have h' : W ≤ V' := fun x hx => (hle hx).2
  have m1 := j.ker.map_ideal (U := ⟨W, hWa⟩) (V := ⟨V, hV⟩) h
  have m2 := j.ker.map_ideal (U := ⟨W, hWa⟩) (V := ⟨V', hV'⟩) h'
  rw [Scheme.Hom.ker_apply, hk, Ideal.map_span, Set.image_singleton] at m1
  rw [Scheme.Hom.ker_apply, hk', Ideal.map_span, Set.image_singleton] at m2
  have m3 := m1.trans m2.symm
  have m4 : (Y.presheaf.map (homOfLE h).op).hom s ∈ Ideal.span {(Y.presheaf.map (homOfLE h').op).hom s'} := by
    have : (Y.presheaf.map (homOfLE h).op).hom s ∈ Ideal.span {(Y.presheaf.map (homOfLE h).op).hom s} :=
      Ideal.subset_span rfl
    exact m3 ▸ this
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 m4
  exact ⟨W, h, h', c, hyW, hc.symm⟩
private lemma off_image {Y T : Scheme.{0}} (j : T ⟶ Y) [IsClosedImmersion j] {V : Y.Opens} {s : Γ(Y, V)}
    (hV : IsAffineOpen V) (hk : RingHom.ker (j.app V).hom = Ideal.span {s}) (y : Y) (hy : y ∈ V)
    (hj : y ∉ Set.range j) : y ∈ Y.basicOpen s := by
  by_contra hns
  apply hj
  have h1 : y ∈ j.ker.support := by
    rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨V, hV⟩) hy, Scheme.mem_zeroLocus_iff]
    intro g hg hgy
    rw [Scheme.Hom.ker_apply] at hg
    have hg' : g ∈ RingHom.ker (j.app V).hom := hg
    rw [hk] at hg'
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hg'
    rw [Scheme.basicOpen_mul] at hgy
    exact hns hgy.2
  have h2 : y ∈ (j.ker.support : Set Y) := h1
  rw [Scheme.Hom.support_ker, j.isClosedEmbedding.isClosed_range.closure_eq] at h2
  exact h2
private lemma line_core {Y : Scheme.{0}} {I : Type} (U : I → Y.Opens) (s : ∀ i, Γ(Y, U i))
    (haff : ∀ i, IsAffineOpen (U i)) (hnz : ∀ i, s i ∈ nonZeroDivisors Γ(Y, U i)) (hcov : ∀ y : Y, ∃ i, y ∈ U i)
    (hdiv : ∀ i i' y, y ∈ U i → y ∈ U i' → ∃ (W : Y.Opens) (h : W ≤ U i) (h' : W ≤ U i') (c : Γ(Y, W)), y ∈ W ∧
      (Y.presheaf.map (homOfLE h).op).hom (s i) = c * (Y.presheaf.map (homOfLE h').op).hom (s i')) :
    ∃ (D : E.LineData Y) (f : ∀ {V : Scheme.{0}} (_ : V ⟶ D.Y), Γ(V, ⊤)),
      Etale D.f ∧
      (∀ {V' V : Scheme.{0}} (g : V' ⟶ V) (a : V ⟶ D.Y), f (g ≫ a) = g.appTop.hom (f a)) ∧
      (∀ {V : Scheme.{0}} (a b : V ⟶ D.Y) (h : a ≫ D.f = b ≫ D.f), f a = (D.u a b h : Γ(V, ⊤)) * f b) ∧
      (∀ {V : Scheme.{0}} (a : V ⟶ D.Y), (∀ (v : V) i, (a ≫ D.f) v ∈ U i → (a ≫ D.f) v ∈ Y.basicOpen (s i)) → IsUnit (f a)) ∧
      ∀ i, ∃ σ : (U i : Scheme.{0}) ⟶ D.Y, σ ≫ D.f = (U i).ι ∧ f σ = (U i).topIso.inv.hom (s i) := by
  let C : Scheme.{0} := ∐ fun i => (U i : Scheme.{0})
  let F : C ⟶ Y := Sigma.desc fun i => (U i).ι
  have hF (i) : Sigma.ι (fun i => (U i : Scheme.{0})) i ≫ F = (U i).ι := Sigma.ι_desc _ _
  have hEt : Etale F := IsZariskiLocalAtSource.sigmaDesc fun i => inferInstance
  have hFl : Flat F := IsZariskiLocalAtSource.sigmaDesc fun i => inferInstance
  have hSm : Smooth F := IsZariskiLocalAtSource.sigmaDesc fun i => inferInstance
  have hSu : Surjective F := ⟨fun y => by
    obtain ⟨i, hi⟩ := hcov y
    have e : (Sigma.ι (fun i => (U i : Scheme.{0})) i ≫ F) ⟨y, hi⟩ = y := by
      rw [hF]
      rfl
    exact ⟨_, (Scheme.Hom.comp_apply _ _ _).symm.trans e⟩⟩
  obtain ⟨s0, hs0⟩ := sigma_section (fun i => (U i : Scheme.{0})) fun i => (U i).topIso.inv.hom (s i)
  have hreg : Reg s0 := reg_sigma _ _ fun i => by
    rw [hs0]
    have : IsAffine (U i : Scheme.{0}) := haff i
    exact reg_of_affine (nzd_topIso (hnz i))
  have hd {X : Scheme.{0}} (a b : X ⟶ C) (h : a ≫ F = b ≫ F) (hb : Reg (b.appTop.hom s0)) :
      ∃ w : Γ(X, ⊤), a.appTop.hom s0 = w * b.appTop.hom s0 :=
    glue_div _ _ hb (local_div U s hdiv hs0 a b h)
  obtain ⟨w, hw⟩ := hd (pullback.fst F F) (pullback.snd F F) pullback.condition (reg_flat _ hreg)
  obtain ⟨w', hw'⟩ := hd (pullback.snd F F) (pullback.fst F F) pullback.condition.symm (reg_flat _ hreg)
  have hww : w * w' = 1 := by
    refine sub_eq_zero.1 (reg_cancel_top (reg_flat (pullback.fst F F) hreg) _ ?_)
    rw [sub_mul, mul_assoc, ← hw', ← hw, one_mul, sub_self]
  let wu : (Γ(pullback F F, ⊤))ˣ := ⟨w, w', hww, by rw [mul_comm]; exact hww⟩
  let u : ∀ {V : Scheme.{0}} (a b : V ⟶ C), a ≫ F = b ≫ F → (Γ(V, ⊤))ˣ := fun a b h =>
    Units.map (pullback.lift a b h).appTop.hom.toMonoidHom wu
  have hu {V : Scheme.{0}} (a b : V ⟶ C) (h : a ≫ F = b ≫ F) :
      a.appTop.hom s0 = (u a b h : Γ(V, ⊤)) * b.appTop.hom s0 := by
    have e1 := congrArg (pullback.lift a b h).appTop.hom hw
    rw [map_mul, ← appTop_comp, ← appTop_comp, pullback.lift_fst, pullback.lift_snd] at e1
    exact e1
  have unat {V' V : Scheme.{0}} (g : V' ⟶ V) (a b : V ⟶ C) (h : a ≫ F = b ≫ F) :
      u (g ≫ a) (g ≫ b) (by rw [Category.assoc, h, Category.assoc]) = Units.map g.appTop.hom.toMonoidHom (u a b h) := by
    apply Units.ext
    have e : pullback.lift (g ≫ a) (g ≫ b) (by rw [Category.assoc, h, Category.assoc]) = g ≫ pullback.lift a b h := by
      exact pullback.hom_ext (by rw [pullback.lift_fst, Category.assoc, pullback.lift_fst])
        (by rw [pullback.lift_snd, Category.assoc, pullback.lift_snd])
    change (pullback.lift (g ≫ a) (g ≫ b) _).appTop.hom w = g.appTop.hom ((pullback.lift a b h).appTop.hom w)
    rw [e, appTop_comp]
  have ukey {V : Scheme.{0}} (a b c : V ⟶ C) (h : a ≫ F = b ≫ F) (h' : b ≫ F = c ≫ F) (hc : Reg (c.appTop.hom s0)) :
      u a b h * u b c h' = u a c (h.trans h') := by
    apply Units.ext
    refine sub_eq_zero.1 (reg_cancel_top hc _ ?_)
    rw [sub_mul, Units.val_mul, mul_assoc, ← hu, ← hu, ← hu, sub_self]
  have ucoc {V : Scheme.{0}} (a b c : V ⟶ C) (h : a ≫ F = b ≫ F) (h' : b ≫ F = c ≫ F) :
      u a b h * u b c h' = u a c (h.trans h') := by
    let Q := pullback (pullback.snd F F) (pullback.fst F F)
    let q1 : Q ⟶ C := pullback.fst _ _ ≫ pullback.fst F F
    let q2 : Q ⟶ C := pullback.fst _ _ ≫ pullback.snd F F
    let q3 : Q ⟶ C := pullback.snd _ _ ≫ pullback.snd F F
    have hq : pullback.fst (pullback.snd F F) (pullback.fst F F) ≫ pullback.snd F F =
        pullback.snd (pullback.snd F F) (pullback.fst F F) ≫ pullback.fst F F := pullback.condition
    have k1 : q1 ≫ F = q2 ≫ F := by
      simp only [q1, q2, Category.assoc]
      rw [pullback.condition (f := F) (g := F)]
    have k2 : q2 ≫ F = q3 ≫ F := by
      simp only [q2, q3]
      rw [hq, Category.assoc, Category.assoc, pullback.condition (f := F) (g := F)]
    have hk := ukey q1 q2 q3 k1 k2 (reg_flat _ hreg)
    let l : V ⟶ Q := pullback.lift (pullback.lift a b h) (pullback.lift b c h') (by rw [pullback.lift_snd, pullback.lift_fst])
    have hl1 : l ≫ pullback.fst _ _ = pullback.lift a b h := pullback.lift_fst _ _ _
    have hl2 : l ≫ pullback.snd _ _ = pullback.lift b c h' := pullback.lift_snd _ _ _
    have l1 : l ≫ q1 = a := by
      simp only [q1]
      rw [← Category.assoc, hl1, pullback.lift_fst]
    have l2 : l ≫ q2 = b := by
      simp only [q2]
      rw [← Category.assoc, hl1, pullback.lift_snd]
    have l3 : l ≫ q3 = c := by
      simp only [q3]
      rw [← Category.assoc, hl2, pullback.lift_snd]
    have ucg {a a' b b' : V ⟶ C} (e : a = a') (e' : b = b') (h) (h') : u a b h = u a' b' h' := by
      subst e e'
      rfl
    have hk' := congrArg (Units.map l.appTop.hom.toMonoidHom) hk
    rw [map_mul, ← unat, ← unat, ← unat] at hk'
    rw [ucg l1.symm l2.symm h (by simp only [Category.assoc, k1]), ucg l2.symm l3.symm h' (by simp only [Category.assoc, k2]),
      ucg l1.symm l3.symm (h.trans h') (by simp only [Category.assoc, k1, k2])]
    exact hk'
  refine ⟨{ Y := C, f := F, sm := hSm, surj := hSu, u := u, nat := unat, coc := ucoc }, fun a => a.appTop.hom s0, hEt,
    fun g a => appTop_comp g a s0, hu, ?_, fun i => ⟨Sigma.ι (fun i => (U i : Scheme.{0})) i, hF i, hs0 i⟩⟩
  intro V a ha
  refine V.toRingedSpace.isUnit_of_isUnit_germ ⊤ _ fun v hv => (V.mem_basicOpen _ v hv).1 ?_
  have e1 : a v ∈ C.basicOpen s0 := by
    obtain ⟨⟨i, p⟩, hp⟩ := (sigmaMk fun i => (U i : Scheme.{0})).surjective (a v)
    rw [sigmaMk_mk] at hp
    have hy : (a ≫ F) v = p.1 := by
      rw [Scheme.Hom.comp_apply, ← hp, ← Scheme.Hom.comp_apply, hF]
      rfl
    have h1 := ha v i (hy ▸ p.2)
    rw [hy, ← Scheme.Opens.ι_image_basicOpen_topIso_inv] at h1
    obtain ⟨q, hq, hqp⟩ := h1
    have hqp' : q = p := (U i).ι.isOpenEmbedding.injective hqp
    subst hqp'
    have h2 : q ∈ Sigma.ι (fun i => (U i : Scheme.{0})) i ⁻¹ᵁ C.basicOpen s0 := by
      rw [Scheme.preimage_basicOpen]
      exact (hs0 i).symm ▸ hq
    exact hp ▸ h2
  have e2 : v ∈ a ⁻¹ᵁ C.basicOpen s0 := e1
  rw [Scheme.preimage_basicOpen] at e2
  exact e2
end UpperTheory.Gal.KunnethLefschetz.G
end
end

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry CrystallineSemistableComparison TopologicalSpace
open UpperTheory UpperTheory.Gal UpperTheory.Gal.KunnethLefschetz UpperTheory.Gal.KunnethLefschetz.G
namespace UpperTheory.Gal.KunnethLefschetz.G
theorem _root_.solution : LineEx := by
  intro Y T j _ hc
  let I := {p : (Σ V : Y.Opens, Γ(Y, V)) // IsAffineOpen p.1 ∧ p.2 ∈ nonZeroDivisors Γ(Y, p.1) ∧
    RingHom.ker (j.app p.1).hom = Ideal.span {p.2}}
  obtain ⟨D, f, hEt, h1, h2, h3, h4⟩ := line_core (I := I) (fun i => i.1.1) (fun i => i.1.2) (fun i => i.2.1)
    (fun i => i.2.2.1)
    (fun y => by
      obtain ⟨V, s, hy, ha, hn, hk⟩ := hc y
      exact ⟨⟨⟨V, s⟩, ha, hn, hk⟩, hy⟩)
    (fun i i' y hy hy' => ker_div j i.2.1 i'.2.1 i.2.2.2 i'.2.2.2 y hy hy')
  refine ⟨D, f, h1, h2, fun a ha => h3 a fun v i hv => off_image j i.2.1 i.2.2.2 _ hv (ha v), ?_, ?_⟩
  · refine top_le_iff.1 fun y _ => ?_
    obtain ⟨V, s, hy, ha, hn, hk⟩ := hc y
    obtain ⟨σ, hσ, -⟩ := h4 ⟨⟨V, s⟩, ha, hn, hk⟩
    exact Opens.mem_sSup.2 ⟨V, ⟨σ, hσ⟩, hy⟩
  · exact ⟨hEt, fun V s ha hn hk => h4 ⟨⟨V, s⟩, ha, hn, hk⟩⟩
end UpperTheory.Gal.KunnethLefschetz.G
