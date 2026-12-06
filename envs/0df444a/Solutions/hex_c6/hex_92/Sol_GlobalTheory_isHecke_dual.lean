-- Prove2me | solution 1 for GlobalTheory.isHecke_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:41:22.592869+00:00
-- url     : https://prove2.me/submissions/c4eefc6d-e59c-42b5-97ac-e6173a20c696

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_bd.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_KerScheme
import Definitions.hex_7d.hex_63.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_HeckeKerZero
import Definitions.hex_08.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenMovePow
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_1f.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CardEqMapMulKer
import Theorems.hex_67.hex_cc.Thm_GlobalTheory_HeckeDual_card_dual_ker
import Theorems.hex_ff.hex_f5.Thm_GlobalTheory_HeckeDual_exists_lift
import Theorems.hex_3d.hex_b9.Thm_GlobalTheory_HeckeDual_kerSet_unit
import Theorems.hex_aa.hex_ae.Thm_GlobalTheory_HeckeDual_map_bar_map_bar
import Theorems.hex_13.hex_72.Thm_GlobalTheory_HeckeDual_absNorm_map_bar
import Theorems.hex_92.hex_3c.Thm_GlobalTheory_HeckeDual_mem_tors_mul
import Theorems.hex_e9.hex_c2.Thm_GlobalTheory_HeckeDual_card_pow_ker
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_27.hex_94.Thm_GlobalTheory_IsSymplecticBasis_exists_lift
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_e0.hex_da.Thm_GlobalTheory_LiftsToDetOne_mul
import Theorems.hex_b0.hex_d8.Thm_GlobalTheory_LiftsToSymplectic_mul
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_65.hex_eb.Thm_GlobalTheory_MulSplit_IsG_mul
import Theorems.hex_90.hex_c2.Thm_GlobalTheory_PairingLevels_Rep_mul
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_c8.hex_11.Thm_GlobalTheory_SecAff_exists_lift
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_1b.hex_ef.Thm_GlobalTheory_SecRingIso_FnCorresp_mul
import Theorems.hex_28.hex_9f.Thm_GlobalTheory_SecRingIso_IsQuot_mul
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_1c.hex_e2.Thm_GlobalTheory_SmallExtLift_exists_lift
import Theorems.hex_91.hex_6c.Thm_GlobalTheory_SmoothDescent_exists_lift
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_WeilMul_CommV_mul
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_79.hex_0b.Thm_GlobalTheory_weilIs_along_hom
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_f1.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TWO_exists_lift
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul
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
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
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
open scoped CategoryTheory.Obj
open GlobalTheory.HkFam
noncomputable section
open GlobalTheory
open HeckeDual HeckeKerModel
namespace GlobalTheory
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (𝔓 : Ideal (𝓞 E)) (p i : ℕ) (S : Scheme.{0}) (s : S ⟶ Sp (KA l)) (o o' : Ob D l s) (ψ : o.t.G ⟶ o'.t.G) (ψ' : o'.t.G ⟶ o.t.G), admitted l 𝔓 p → IsHecke o o' 𝔓 p i ψ → IsIsog o' o p ψ' → ψ ≫ ψ' = 𝟙 o.t.G ^ p ^ 2 → IsHecke o' o (𝔓.map (H.bar : 𝓞 E →+* 𝓞 E)) p i ψ' := by
  rintro E _ _ _ H D l P p i S s o o' ψ ψ' ⟨-, -, hp, hpP, -⟩ ⟨⟨⟨hm, hfin, -, hsurj, hlin, hLB⟩, -⟩, K, hK, hH⟩ h' hψ
  have hpr := o.proper
  have hm' := h'.1.1
  have hlin' := h'.1.2.2.2.2.1
  refine ⟨h', _, kerSet_unit ψ', fun k _ _ x => ?_⟩
  obtain ⟨C, hC, c1, c2, c3, -, c5, c6⟩ := hH k x
  let f : (Over.mk x ⟶ o.t.G) →* (Over.mk x ⟶ o'.t.G) := MonoidHom.mk' (· ≫ ψ) fun a b => MonObj.mul_comp a b ψ
  let g : (Over.mk x ⟶ o'.t.G) →* (Over.mk x ⟶ o.t.G) := MonoidHom.mk' (· ≫ ψ') fun a b => MonObj.mul_comp a b ψ'
  have hCf : C = f.ker := Subgroup.ext fun z => (hC z).trans (hK k x z).symm
  subst hCf
  have hf : Function.Surjective f := fun y => exists_lift ψ x y
  have hg : ∀ z, g (f z) = z ^ p ^ 2 := fun z => by
    change (z ≫ ψ) ≫ ψ' = _
    rw [Category.assoc, hψ, MonObj.comp_pow, Category.comp_id]
  have hfa : ∀ z a, f (z ≫ o.t.act.act a) = f z ≫ o'.t.act.act a := fun z a => by
    change (z ≫ _) ≫ ψ = (z ≫ ψ) ≫ _
    rw [Category.assoc, hlin, Category.assoc]
  have hp0 := hp.pos
  have hq0 : 0 < p ^ 2 := pow_pos hp0 2
  have hsq : Ideal.span {((p ^ 2 : ℕ) : 𝓞 E)} = Ideal.span {(p : 𝓞 E)} * Ideal.span {(p : 𝓞 E)} := by
    rw [Ideal.span_singleton_mul_span_singleton, Nat.cast_pow, sq]
  obtain ⟨-, I, -⟩ := o.geom k x (Spec.preimage (x ≫ s)).hom (Spec.map_preimage (x ≫ s)).symm
  obtain ⟨-, I', -⟩ := o'.geom k x (Spec.preimage (x ≫ s)).hom (Spec.map_preimage (x ≫ s)).symm
  have tk : ∀ (u : Ob D l s) (n : ℕ), u.t.tors (Over.mk x) (Ideal.span {(n : 𝓞 E)}) =
      ((powMonoidHom n : (Over.mk x ⟶ u.t.G) →* (Over.mk x ⟶ u.t.G)).ker : Set _) := fun u n =>
    Set.ext fun z => mem_tors_span u.t z n
  obtain ⟨d5, d6⟩ := card_dual_ker f g p (p ^ (2 * (Module.finrank ℚ E / 2 * (D.p + D.q)))) hf hg
    (pow_ne_zero _ hp0.ne') (by have := card_pow_ker o k x hp0; rw [tk] at this; exact this)
    (by have := card_pow_ker o k x hq0; rw [tk, ← pow_mul, Nat.mul_comm, pow_mul] at this; exact this) c5
    (fun z hz => by
      obtain ⟨a, rfl⟩ := (I.onto p hp0 z).1 hz
      exact ⟨_, I.tower p p hp0 hp0 a⟩)
  refine ⟨g.ker, fun z => kerSet_unit ψ' k x z, fun y hy a => ?_, fun J hJ y hy => ?_, fun y hy a ha => ?_,
    fun y hy y' hy' => ?_, d5, ?_⟩
  · have := o.t.act.hom a
    change (y ≫ _) ≫ ψ' = 1
    rw [Category.assoc, hlin', ← Category.assoc, show y ≫ ψ' = 1 from hy]
    simp
  · obtain ⟨z, rfl⟩ := hf y
    have h1 := mem_tors_mul o.t z J _ fun a ha => c3 (show f _ = 1 from (hfa z a).trans (hy a ha))
    rw [mul_left_comm, hJ, ← hsq, mem_tors_span] at h1
    exact (hg z).trans h1
  · obtain ⟨z, rfl⟩ := hf y
    have hz : z ∈ o.t.tors (Over.mk x) (Ideal.span {((p ^ 2 : ℕ) : 𝓞 E)}) :=
      (mem_tors_span o.t z _).2 ((hg z).symm.trans hy)
    rw [map_bar_map_bar] at ha
    obtain ⟨J, hJ⟩ : P ∣ Ideal.span {(p : 𝓞 E)} :=
      Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hpP)
    rw [← hfa]
    refine c2 J (by rw [hJ, _root_.mul_comm]) fun b hb => ?_
    rw [Category.assoc, ← o.t.act.mul]
    refine hz _ ?_
    have := Ideal.mul_mem_mul ha hb
    rwa [_root_.mul_assoc, ← hJ, ← hsq] at this
  · obtain ⟨z, rfl⟩ := hf y
    obtain ⟨z', rfl⟩ := hf y'
    have hz : z ^ p ^ 2 = 1 := (hg z).symm.trans hy
    have hz' : z' ^ p ^ 2 = 1 := (hg z').symm.trans hy'
    obtain ⟨a, ha⟩ := (I.onto _ hq0 z).1 hz
    obtain ⟨a', ha'⟩ := (I.onto _ hq0 z').1 hz'
    obtain ⟨b, hb⟩ := (I'.onto _ hq0 (f z)).1 (by rw [← map_pow, hz, map_one])
    obtain ⟨b', hb'⟩ := (I'.onto _ hq0 (f z')).1 (by rw [← map_pow, hz', map_one])
    have w := I.isom _ hq0 a a'
    have w' := I'.isom _ hq0 b b'
    rw [ha, ha'] at w
    rw [hb, hb'] at w'
    have e := (weilIs_along_hom firstFiveLaws.1.globalFns S _ _ ψ _ _ (p ^ 2) _ _ z z' _ _
      ⟨o.t.semi.comm, o.t.semi.smooth, o.proper, o.t.semi.geomConnected⟩
      ⟨o'.t.semi.comm, o'.t.semi.smooth, o'.proper, o'.t.semi.geomConnected⟩ o.t.PP.isLB o'.t.PP.isLB hm hLB w').2 w
    have e1 : (unitOn (I.ζ (p ^ 2) ^ D.EF a a')) ^ p ^ 2 = 1 := by
      have h2 : (I.ζ (p ^ 2) ^ D.EF a a') ^ p ^ 2 = 1 := by
        rw [← zpow_natCast, ← zpow_mul, _root_.mul_comm, zpow_mul, zpow_natCast, (I.ζ_prim _ hq0).pow_eq_one, one_zpow]
      exact (map_pow (Units.map _) _ _).symm.trans ((congrArg _ h2).trans (map_one _))
    have e2 : unitOn (I'.ζ (p ^ 2) ^ D.EF b b') = 1 := e.trans e1
    rw [e2] at w'
    exact_mod_cast w'
  · rw [absNorm_map_bar, card_pow_ker o' k x hp0, ← card_pow_ker o k x hp0, c6, tk, tk]
    exact congrArg (· * _) d6.symm
end GlobalTheory
