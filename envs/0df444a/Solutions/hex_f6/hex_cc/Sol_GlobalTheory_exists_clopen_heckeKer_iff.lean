-- Prove2me | solution 1 for GlobalTheory.exists_clopen_heckeKer_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T18:04:49.635889+00:00
-- url     : https://prove2.me/submissions/9eacb07d-8714-46e4-8fd7-8c4370dd1c2e

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_bd.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_KerScheme
import Definitions.hex_55.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_42.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsClopenWeilIsIff
import Definitions.hex_9f.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFiniteEtaleLevelCoverOfPowEqOne
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_b1.hex_69.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsClopenLocusTorsionSectionsHeckeKernel
import Theorems.hex_46.hex_a6.Thm_GlobalTheory_HkClopen_range_subset_iff
import Theorems.hex_89.hex_65.Thm_GlobalTheory_HkClopen_Loc_congr
import Theorems.hex_87.hex_aa.Thm_GlobalTheory_HkClopen_Loc_comb
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_HkClopen_Loc_const
import Theorems.hex_a1.hex_25.Thm_GlobalTheory_HkClopen_Loc_and
import Theorems.hex_f9.hex_7d.Thm_GlobalTheory_HkClopen_Loc_imp_const
import Theorems.hex_62.hex_bb.Thm_GlobalTheory_HkClopen_Loc_all
import Theorems.hex_9e.hex_1a.Thm_GlobalTheory_HkClopen_Loc_ex
import Theorems.hex_c5.hex_f0.Thm_GlobalTheory_HkClopen_Loc_all_mem
import Theorems.hex_4c.hex_69.Thm_GlobalTheory_HkClopen_Loc_all_range
import Theorems.hex_37.hex_9c.Thm_GlobalTheory_HkClopen_loc_eq
import Theorems.hex_85.hex_97.Thm_GlobalTheory_HkClopen_loc_weil
import Theorems.hex_c7.hex_ff.Thm_GlobalTheory_HkClopen_finite_range
import Theorems.hex_45.hex_a2.Thm_GlobalTheory_HkClopen_comp_act_natCast
import Theorems.hex_29.hex_7f.Thm_GlobalTheory_HkClopen_card_eq_torsCount
import Theorems.hex_a5.hex_85.Thm_GlobalTheory_HkClopen_heckeKer_iff
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_94.hex_70.Thm_GlobalTheory_AbLaw_SecOn_finite
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_AmpleLocal_kill
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_b5.hex_71.Thm_GlobalTheory_Descent_finite
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_c6.hex_6e.Thm_GlobalTheory_GeomPointSections_PullRel_add
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_f0.hex_e0.Thm_GlobalTheory_KerPow_HasGen_comb
import Theorems.hex_82.hex_66.Thm_GlobalTheory_KerPow_LocGen_comb
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_39.hex_7d.Thm_GlobalTheory_SecRingIso_FnCorresp_add
import Theorems.hex_02.hex_1d.Thm_GlobalTheory_SecRingIso_IsQuot_add
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_c4.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_add
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.HkFam
noncomputable section
open GlobalTheory
open HkClopen
namespace GlobalTheory
theorem _root_.solution :
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (𝔓 : Ideal (𝓞 E)) (p i n : ℕ) (S : Scheme.{0}) (s : S ⟶ Sp (KA l)) (o : Ob D l s) (σ : Fin n → (𝟙_ (Over S) ⟶ o.t.G)), admitted l 𝔓 p → (∀ j, σ j ^ p ^ 2 = 1) → ∃ V : S.Opens, IsClosed (V : Set S) ∧ ∀ (k : Type) [Field k] [IsAlgClosed k] (x : Sp k ⟶ S), Set.range x ⊆ V ↔ (Function.Injective fun j => x ≫ (σ j).left) ∧ ∃ C : Subgroup (Over.mk x ⟶ o.t.G), (C : Set _) = Set.range (fun j => toUnit (Over.mk x) ≫ σ j) ∧ o.t.HeckeKer (Over.mk x) D 𝔓 p i C := by
  intro E _ _ _ H D l 𝔓 p i n S s o σ hA hσ
  obtain ⟨-, -, hp, -, -⟩ := hA
  have hN : 0 < p ^ 2 := pow_pos hp.pos 2
  have hu : IsUnit ((p ^ 2 : ℕ) : Γ(S, ⊤)) := by
    have := ((baseKA l).unit _ hN).map ((Scheme.ΓSpecIso (CommRingCat.of (KA l))).inv ≫ s.appTop).hom
    rwa [map_natCast] at this
  have eqv := loc_eq o.t.G (ObjDim.isAbelianScheme o) _ hu
  have hact : ∀ j a, (σ j ≫ o.t.act.act a) ^ p ^ 2 = 1 := fun j a => by
    have := o.t.act.hom a
    rw [← MonObj.pow_comp, hσ, MonObj.one_comp]
  have hfin : ∀ j, (Set.range fun a => σ j ≫ o.t.act.act a).Finite := fun j =>
    finite_range _ (fun a b => by rw [o.t.act.add, MonObj.comp_mul]) hN (hact j)
  have kill : ∀ j (J : Ideal (𝓞 E)), Loc fun k _ _ (x : Sp k ⟶ S) =>
      ∀ a ∈ J, (toUnit (Over.mk x) ≫ σ j) ≫ o.t.act.act a = 1 := fun j J =>
    (Loc.all_range _ (hfin j) J (P := fun τ k _ _ x => toUnit (Over.mk x) ≫ τ = toUnit (Over.mk x) ≫ 1)
      fun a => eqv _ _ (hact j a) (one_pow _)).congr fun k _ _ x => by
        simp only [Category.assoc, MonObj.comp_one, SetLike.mem_coe]
  have hJ : {J | J * 𝔓 = Ideal.span {(p : 𝓞 E)}}.Finite := by
    refine Set.Subsingleton.finite fun J hJ J' hJ' => ?_
    have h0 : 𝔓 ≠ 0 := by
      rintro rfl
      have : Ideal.span {(p : 𝓞 E)} = ⊥ := by rw [← show J * 0 = _ from hJ, mul_zero]; rfl
      exact hp.ne_zero (Nat.cast_eq_zero.1 (Ideal.span_singleton_eq_bot.1 this))
    exact mul_right_cancel₀ h0 (hJ.trans hJ'.symm)
  have L1 := Loc.all fun j => Loc.all fun j' => (eqv _ _ (hσ j) (hσ j')).imp_const (j = j')
  have L2 := Loc.ex fun j => eqv _ _ (hσ j) (one_pow _)
  have L3 := Loc.all fun j => Loc.all fun j' => Loc.ex fun m =>
    eqv _ (σ j * σ j') (hσ m) (by rw [mul_pow, hσ, hσ, _root_.one_mul])
  have L4 := Loc.all fun j => Loc.ex fun m => eqv _ (σ j)⁻¹ (hσ m) (by rw [inv_pow, hσ, inv_one])
  have L5 := Loc.all fun j => Loc.all_range _ (hfin j) Set.univ
    (P := fun τ k _ _ x => ∃ m, toUnit (Over.mk x) ≫ σ m = toUnit (Over.mk x) ≫ τ)
    fun a => Loc.ex fun m => eqv _ _ (hσ m) (hact j a)
  have L6 := Loc.all_mem hJ fun J _ => Loc.comb (fun j => kill j J) fun f => Nat.card {j // f j} = torsCount D p J
  have L7 := Loc.all fun j => kill j (Ideal.span {(p : 𝓞 E)} * 𝔓.map (H.bar : 𝓞 E →+* 𝓞 E))
  have L8 := Loc.all fun j => Loc.all fun j' => loc_weil (Obj.toPolAV o) _ hN hu _ _ (hσ j) (hσ j')
  have liftZP_newton := Loc.const (S := S) (n = p ^ (2 * (Module.finrank ℚ E / 2 * (D.p + D.q))))
  have ParameterUpperBound := Loc.comb (fun j => kill j (Ideal.span {(p : 𝓞 E)})) fun f =>
    torsCount D p (Ideal.span {(p : 𝓞 E)}) = Nat.card {j // f j} * Ideal.absNorm 𝔓 ^ i
  obtain ⟨V, hV, HV⟩ := L1.and (L2.and (L3.and (L4.and (L5.and (L6.and (L7.and (L8.and (liftZP_newton.and ParameterUpperBound))))))))
  refine ⟨⟨V, hV.isOpen⟩, hV.isClosed, fun k _ _ x => ?_⟩
  obtain ⟨-, I, -⟩ := o.geom k x (Spec.preimage (x ≫ s)).hom (Spec.map_preimage (x ≫ s)).symm
  have key := heckeKer_iff D o.t (Over.mk x) 𝔓 p i n (fun j => toUnit (Over.mk x) ≫ σ j) (torsCount D p)
    fun J hJ => card_eq_torsCount I hp.pos (fun y => comp_act_natCast o.t.act y p) J hJ
  have hinj : (Function.Injective fun j => x ≫ (σ j).left) ↔
      Function.Injective fun j => toUnit (Over.mk x) ≫ σ j :=
    ⟨fun h a b e => h (congrArg (·.left) e), fun h a b e => h (Over.OverMorphism.ext e)⟩
  rw [hinj, key]
  refine ((range_subset_iff x V).trans (HV k x)).trans ?_
  simp only [MonObj.comp_one, MonObj.comp_mul, GrpObj.comp_inv, Category.assoc]
  rfl
end GlobalTheory
