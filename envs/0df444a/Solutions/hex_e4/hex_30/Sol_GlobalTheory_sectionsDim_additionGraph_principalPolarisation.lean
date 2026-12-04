-- Prove2me | solution 1 for GlobalTheory.sectionsDim_additionGraph_principalPolarisation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:56:08.94534+00:00
-- url     : https://prove2.me/submissions/7497b1db-c28f-45c7-8b9e-0cc22465ae23

import Mathlib
import Definitions.hex_b9.hex_40.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SectionsHaveFiniteDimension
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_45.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SectionsHaveFiniteDimensionInvarianceIsomorphism
import Definitions.hex_40.hex_be.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PrincipalPolarisationVolumeFormSymmetricAmpleStatement
import Definitions.hex_b9.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SectionsCountSqEqDetFormOnTorsionStatement
import Definitions.hex_5e.hex_61.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SqIsPowGrp
import Definitions.hex_11.hex_18.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SectionsDimAdditionGraphPrincipalPolarisation
import Theorems.hex_1c.hex_0a.Thm_GlobalTheory_AdditionGraph_existsUnique_prod_single
import Theorems.hex_49.hex_d3.Thm_GlobalTheory_AdditionGraph_act_prod_single
import Theorems.hex_1e.hex_48.Thm_GlobalTheory_AdditionGraph_eq_of_forall_zmod
import Theorems.hex_38.hex_a1.Thm_GlobalTheory_AdditionGraph_linComb_equiv
import Theorems.hex_c8.hex_ee.Thm_GlobalTheory_AdditionGraph_isMonHom_mul
import Theorems.hex_16.hex_28.Thm_GlobalTheory_AdditionGraph_lam_add
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_AmpleLocal_Sc_pow
import Theorems.hex_4a.hex_b1.Thm_GlobalTheory_BundleForm_lam_comm
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_b4.hex_17.Thm_GlobalTheory_Cartier_SecMaps_isGen
import Theorems.hex_30.hex_e9.Thm_GlobalTheory_CechPic_cls_cube_two
import Theorems.hex_b1.hex_04.Thm_GlobalTheory_CechPic_cls_div
import Theorems.hex_a1.hex_d0.Thm_GlobalTheory_CechPic_cls_lbPow
import Theorems.hex_7f.hex_2a.Thm_GlobalTheory_CechPic_cls_linComb
import Theorems.hex_a1.hex_97.Thm_GlobalTheory_CechPic_cls_pull
import Theorems.hex_df.hex_93.Thm_GlobalTheory_CechPic_lam_comm
import Theorems.hex_3c.hex_22.Thm_GlobalTheory_CechPic_lam_mul_left
import Theorems.hex_b3.hex_4e.Thm_GlobalTheory_CechPic_lam_nsmul
import Theorems.hex_bc.hex_17.Thm_GlobalTheory_CechPic_lam_pow_right
import Theorems.hex_a5.hex_5d.Thm_GlobalTheory_CechPic_lam_pull
import Theorems.hex_69.hex_74.Thm_GlobalTheory_CechPic_pull_comp
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_ca.hex_b9.Thm_GlobalTheory_HasQExpansion_pow
import Theorems.hex_c2.hex_8f.Thm_GlobalTheory_IsAmpleLB_exists_isGenerated_pow
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_73.hex_dc.Thm_GlobalTheory_MulSplit_IsG_pow
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_ec.hex_9c.Thm_GlobalTheory_SecDim_lbPow_mul_and_pull_and_sectionsFiniteDim_iso_invariant
import Theorems.hex_bf.hex_ce.Thm_GlobalTheory_SectionCount_PolyHom_sq
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_a0.hex_f8.Thm_GlobalTheory_SquarePol_exists_square
import Theorems.hex_da.hex_aa.Thm_GlobalTheory_T_principalPolarisation_volume_form_symmetric_ample
import Theorems.hex_25.hex_96.Thm_GlobalTheory_T_sections_count_sq_eq_det_form_on_torsion
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_77.hex_f0.Thm_GlobalTheory_VolPoly_IsSec_pow
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_d5.hex_70.Thm_GlobalTheory_relAmple_iff_isAmpleLB_of_isAffine
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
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
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZV
open GlobalTheory
open GlobalTheory.CechPic GlobalTheory.AdditionGraph
open scoped Kronecker
namespace GlobalTheory
theorem _root_.solution : Out.Laws → Out.Laws2 → ∀ (K : Type) [Field K] [IsAlgClosed K] (P : Out.PolAV (Sp K)) (N : ℕ), 1 ≤ N → ∀ e ≥ 1, SectionsHaveFiniteDimension (P.A ⊗ P.A).hom (lbPow (LB.LinComb P.L (K := Fin 3) ![(fst P.A P.A).left, (snd P.A P.A).left, (fst P.A P.A * snd P.A P.A).left] ![(N : ℤ), (N : ℤ), (N : ℤ)]) e) (3 ^ P.g * (N * e) ^ (2 * P.g)) := by
  intro laws laws₂ K _ _ P N hN e he
  obtain ⟨Q, φ, hp, hq, hg, hQ⟩ := SquarePol.exists_square K P
  have := P.isAb.comm
  have := Q.isAb.comm
  have := P.isAb.proper
  have := Q.isAb.proper
  have hL := P.isLB
  obtain ⟨rig, hrig⟩ := P.rigid
  obtain ⟨cub⟩ := (laws.cube _ P ⟨P.L, rig, hL, hrig⟩ rfl).1
  have hΘ : ∃ t : LB.Gen (Theta P.A P.L), t.IsGen := ⟨cub.t, cub.isGen⟩
  obtain ⟨-, -, hsym, -, -, htor⟩ := GlobalTheory.T.principalPolarisation_volume_form_symmetric_ample laws laws₂ K P
  let Φ := pointsEquiv φ
  set p := φ.hom ≫ fst P.A P.A with hpd
  set q := φ.hom ≫ snd P.A P.A with hqd
  have hpq := isMonHom_mul p q
  set c := cls P.L hL with hc

  let M : LB Q.A.left := LB.LinComb P.L (K := Fin 3) ![p.left, q.left, (p * q).left] ![(N : ℤ), (N : ℤ), (N : ℤ)]
  have hM : M.IsLB := LB.isLB_linComb hL _ _
  have cM : cls M hM = N • (pull p.left c + pull q.left c + pull (p * q).left c) := by
    rw [cls_linComb hL, Fin.sum_univ_three]
    simp [← hc]
  have cQ : cls Q.L Q.isLB = pull p.left c + pull q.left c := by
    rw [(cls_eq_iff Q.isLB (LB.isLB_linComb hL _ _)).2 hQ, cls_linComb hL, Fin.sum_univ_two]
    simp [← hc]

  have hamp : Out.RelAmple Q.A M := by
    obtain ⟨n, hn, hgen⟩ := ((relAmple_iff_isAmpleLB_of_isAffine P.A hL).1 P.ample).exists_isGenerated_pow
    have a₁ := (isAmpleLB_pow_iff Q.isLB (k := n * N) (Nat.mul_pos hn hN)).2
      ((relAmple_iff_isAmpleLB_of_isAffine Q.A Q.isLB).1 Q.ample)
    have a₂ := (hgen.pow N).pull (p * q).left
    have hMn : (lbPow M n).IsLB := LB.isLB_linComb hM _ _
    refine (relAmple_iff_isAmpleLB_of_isAffine Q.A hM).2 ((isAmpleLB_pow_iff hM hn).1
      (a₁.tensor_isGenerated a₂ hMn ((cls_eq_zero_iff (LB.isLB_div (LB.isLB_div hMn a₁.isLB) a₂.isLB)).1 ?_)))
    rw [cls_div (LB.isLB_div hMn a₁.isLB) a₂.isLB, cls_div hMn a₁.isLB, cls_pull (hgen.pow N).isLB,
      cls_lbPow hgen.isLB, cls_lbPow hL, cls_lbPow hM, cls_lbPow Q.isLB, cM, cQ, map_nsmul, map_nsmul, ← hc]
    module

  have hsymM : SymB M := by
    have e₁ : pull (GrpObj.inv : P.A ⟶ P.A).left c = c :=
      ((cls_eq_iff hL (pull_isLB hL _)).2 hsym).symm
    have e₂ : ∀ (r : Q.A ⟶ P.A) [IsMonHom r],
        pull (GrpObj.inv : Q.A ⟶ Q.A).left (pull r.left c) = pull r.left c := fun r _ => by
      rw [← pull_comp, ← Over.comp_left, GrpObj.inv_hom, Over.comp_left, pull_comp, e₁]
    refine (cls_eq_iff hM (pull_isLB hM _)).1 ?_
    rw [cls_pull hM, cM, map_nsmul, map_add, map_add, e₂, e₂, e₂]

  let C : Matrix (Fin 2) (Fin 2) ℕ := !![2 * N, N; N, 2 * N]
  let s : Q.A ⟶ Q.A := (Φ Q.A).symm ![p ^ (2 * N) * q ^ N, p ^ N * q ^ (2 * N)]
  have sp : s ≫ p = p ^ (2 * N) * q ^ N := congrFun ((Φ Q.A).apply_symm_apply _) 0
  have sq : s ≫ q = p ^ N * q ^ (2 * N) := congrFun ((Φ Q.A).apply_symm_apply _) 1
  have hs : ∀ {T : Over (Sp K)} (y : T ⟶ Q.A) (b : Fin 2), Φ T (y ≫ s) b = ∏ a, Φ T y a ^ C b a := by
    intro T y b
    rw [Fin.prod_univ_two]
    fin_cases b
    · change (y ≫ s) ≫ p = (y ≫ p) ^ (2 * N) * (y ≫ q) ^ N
      rw [Category.assoc, sp, MonObj.comp_mul, MonObj.comp_pow, MonObj.comp_pow]
    · change (y ≫ s) ≫ q = (y ≫ p) ^ N * (y ≫ q) ^ (2 * N)
      rw [Category.assoc, sq, MonObj.comp_mul, MonObj.comp_pow, MonObj.comp_pow]
  have hform : FormIs Q M s := by
    refine ⟨laws.rigidity _ _ _ Q.isAb Q.isAb _ ?_, ?_⟩
    · have e₁ : (η[Q.A] : 𝟙_ _ ⟶ Q.A) = 1 := by rw [Hom.one_def]; simp
      rw [e₁]
      refine (Φ _).injective (funext fun b => ?_)
      rw [hs, map_one]
      simp
    · have mr : ∀ {T : Over (Sp K)} (x y z : T ⟶ P.A), lam c x (y * z) = lam c x y + lam c x z := fun x y z => by
        rw [lam_comm, lam_mul_left hL hΘ, lam_comm _ y, lam_comm _ z]
      refine (cls_eq_iff (LB.isLB_linComb hM _ _) (LB.isLB_linComb Q.isLB _ _)).1 ?_
      refine (cls_cube_two hM _ _ _).trans (Eq.trans ?_ (cls_cube_two Q.isLB _ _ _).symm)
      rw [cM, cQ, lam_nsmul]
      simp only [lam_add, lam_pull, Category.assoc, sp, sq, MonObj.comp_mul, MonObj.comp_pow, mr]
      simp only [hc, lam_mul_left hL hΘ, lam_pow_right hL hΘ]
      module

  obtain ⟨l, hl, hlK⟩ : ∃ l : ℕ, l.Prime ∧ (l : K) ≠ 0 := by
    by_cases h : ((2 : ℕ) : K) = 0
    · refine ⟨3, Nat.prime_three, fun h' => one_ne_zero (α := K) ?_⟩
      push_cast at h h'
      linear_combination h' - h
    · exact ⟨2, Nat.prime_two, h⟩
  obtain ⟨δ, -, hδ, hdet⟩ := GlobalTheory.T.sections_count_sq_eq_det_form_on_torsion laws laws₂ K Q M s l hl hlK hM hamp hsymM hform
  have hsq : δ ^ 2 = ((3 * N ^ 2) ^ P.g) ^ 2 := by
    refine eq_of_forall_zmod hl fun j => ?_
    obtain ⟨pt, ⟨h₀, h₁, h₂⟩, -⟩ := htor (l ^ j) (by rw [Nat.cast_pow]; exact pow_ne_zero _ hlK)
    let ε : Fin (2 * Q.g) ≃ Fin 2 × Fin (2 * P.g) := (finCongr (by rw [hg])).trans finProdFinEquiv.symm
    let z : Fin 2 × Fin (2 * P.g) → (Out.baseOver (Sp K) ⟶ Q.A) := fun x => (Φ _).symm (Pi.mulSingle x.1 (pt x.2))
    let D := C.map (Nat.cast : ℕ → ZMod (l ^ j)) ⊗ₖ (1 : Matrix (Fin (2 * P.g)) (Fin (2 * P.g)) (ZMod (l ^ j)))
    have h₃ := hdet j (fun i => z (ε i)) (D.submatrix ε ε) ⟨h₀, fun i => ?_, fun y hy => ?_⟩
      ⟨h₀, fun i => ?_⟩
    · have hC : (C.map (Nat.cast : ℕ → ZMod (l ^ j))).det = 3 * (N : ZMod (l ^ j)) ^ 2 := by
        simp [C, Matrix.det_fin_two]
        ring
      rw [Matrix.det_submatrix_equiv_self, Matrix.det_kronecker, hC, Matrix.det_one, one_pow, _root_.mul_one,
        Fintype.card_fin] at h₃
      push_cast
      rw [h₃, ← pow_mul, _root_.mul_comm P.g]
    · rw [← map_pow, ← Pi.mulSingle_pow, h₁, Pi.mulSingle_one, map_one]
    · have h₄ := existsUnique_prod_single (Φ _) pt (fun y hy => by
        simpa only [Out.linComb, List.prod_ofFn] using h₂ y hy) y hy
      refine ((Equiv.arrowCongr ε.symm (Equiv.refl _)).existsUnique_congr fun a => ?_).1 h₄
      rw [← linComb_equiv ε z fun x => (a x).val]
      rfl
    · exact (act_prod_single (Φ _) pt h₁ C (· ≫ s) hs (ε i)).trans
        (linComb_equiv ε z fun x => (D x (ε i)).val).symm
  have hδ' : δ = (3 * N ^ 2) ^ P.g := Nat.pow_left_injective two_ne_zero hsq
  have H := hδ e he
  rw [show δ * e ^ Q.g = 3 ^ P.g * (N * e) ^ (2 * P.g) by rw [hδ', hg]; ring] at H

  let M' := LB.LinComb P.L (K := Fin 3)
    ![(fst P.A P.A).left, (snd P.A P.A).left, (fst P.A P.A * snd P.A P.A).left] ![(N : ℤ), (N : ℤ), (N : ℤ)]
  have hM' : M'.IsLB := LB.isLB_linComb hL _ _
  have hMe : (lbPow M e).IsLB := LB.isLB_linComb hM _ _
  have hMe' : (lbPow M' e).IsLB := LB.isLB_linComb hM' _ _
  refine ((SecDim.lbPow_mul_and_pull_and_sectionsFiniteDim_iso_invariant K _ (P.A ⊗ P.A).hom _ hMe').2.2.2.2.2 _ ((Over.forget _).mapIso φ) _).2 ?_
  change SectionsHaveFiniteDimension (φ.hom.left ≫ (P.A ⊗ P.A).hom) ((lbPow M' e).pull φ.hom.left) _
  rw [Over.w]
  refine ((SecDim.lbPow_mul_and_pull_and_sectionsFiniteDim_iso_invariant K _ Q.A.hom _ hMe).2.1 _ (pull_isLB hMe' _) ?_).1 _ H
  refine (cls_eq_iff hMe (pull_isLB hMe' _)).1 ?_
  rw [cls_pull hMe', cls_lbPow hM, cls_lbPow hM', cM, cls_linComb hL, Fin.sum_univ_three]
  have e₁ : ∀ r : P.A ⊗ P.A ⟶ P.A, pull φ.hom.left (pull r.left c) = pull (φ.hom ≫ r).left c := fun r => by
    rw [Over.comp_left, pull_comp]
  simp only [← hc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_nsmul, map_add, map_zsmul, e₁,
    MonObj.comp_mul, ← hpd, ← hqd]
  module
end GlobalTheory
