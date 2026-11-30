-- Prove2me | solution 1 for RootFieldNumerics.RF.fibSandwich
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:56:48.762286+00:00
-- url     : https://prove2.me/submissions/9febd7e8-0b0c-47d2-9c6b-986c0f639ee4

import Definitions.hex_02.hex_79.Def_Development_WeilBound_CoreStatements_FlagImmersions_FibSandwich
import Definitions.hex_da.hex_c1.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GhModel
import Definitions.hex_7f.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DifferentGeneratorDualIntegral
import Definitions.hex_fb.hex_53.Def_Development_WeilBound_CoreStatements_FlagImmersions_ExistsIntProj
import Theorems.hex_d5.hex_48.Thm_RootFieldNumerics_RF_Fib_mem_eigSp
import Theorems.hex_0b.hex_50.Thm_RootFieldNumerics_RF_Fib_lat_act
import Theorems.hex_68.hex_7e.Thm_RootFieldNumerics_RF_Fib_val_smul
import Theorems.hex_ec.hex_71.Thm_RootFieldNumerics_RF_Fib_val_sum
import Theorems.hex_e8.hex_fc.Thm_RootFieldNumerics_RF_Fib_val_mem_span
import Theorems.hex_75.hex_1c.Thm_RootFieldNumerics_RF_Fib_val_eig
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_a3.hex_a1.Thm_GlobalTheory_AugCot_map_comp
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_congr
import Theorems.hex_88.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OrderAt_ne_zero
import Theorems.hex_57.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ProjectiveLinePlaces_centre_specializes
import Theorems.hex_2d.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ProjectiveLinePlaces_genMap_specializes
import Theorems.hex_29.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatBasic_mem_eigSp
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_68.hex_12.Thm_GlobalTheory_CompanionTheory_Ar_Lat_not_inFibre_of_coprime
import Theorems.hex_4e.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_add
import Theorems.hex_92.hex_8d.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_smul
import Theorems.hex_05.hex_4b.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_add
import Theorems.hex_ae.hex_eb.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_isTanAt
import Theorems.hex_84.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_smul
import Theorems.hex_cf.hex_7c.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_exists_valAt_iff
import Theorems.hex_f2.hex_f2.Thm_GlobalTheory_CompanionTheory_Ar_LieTangent_genMap_specializes
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_48.hex_69.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_smul
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_f6.hex_35.Thm_PositivityTheory_HtPt_Gh_hodge_tate_free_sandwich
import Theorems.hex_f6.hex_20.Thm_PositivityTheory_HtPt_Gh_htDual_le_lat
import Theorems.hex_a7.hex_4e.Thm_PositivityTheory_HtPt_Gh_unitAt_centre_iff
import Theorems.hex_92.hex_bc.Thm_PositivityTheory_HtPt_Gh_valAt_act
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
import Theorems.hex_7f.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tie
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply


section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar.LieTangent
namespace RootFieldNumerics.RF.Fib
private theorem exists_trace_dual_integral_projector {E : Type} [Field E] [NumberField E] {Ix : Type} [Fintype Ix] [DecidableEq Ix]
    (B : Module.Basis Ix ℤ (𝓞 E)) (A : Matrix Ix Ix ℤ) (d : ℤ) (hd : d ≠ 0)
    (hA : A * Algebra.traceMatrix ℤ B = d • 1) :
    ∃ z : Ix → 𝓞 E, (∀ a j, a * z j = ∑ k, B.repr (a * B k) j • z k) ∧ ∑ k, z k * B k = (d : 𝓞 E) := by
  obtain ⟨z, hz⟩ : ∃ z : Ix → 𝓞 E, ∀ j, z j = ∑ i, A j i • B i := ⟨_, fun _ => rfl⟩
  have hF0 : ∀ j l, Algebra.trace ℤ (𝓞 E) (z j * B l) = if j = l then d else 0 := by
    intro j l
    have h1 := congr_fun (congr_fun hA j) l
    rw [Matrix.mul_apply] at h1
    simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply] at h1
    rw [hz, Finset.sum_mul, map_sum]
    simp only [smul_mul_assoc, map_zsmul, smul_eq_mul]
    rw [h1]
    simp [Matrix.one_apply]
  have hF : ∀ j y, Algebra.trace ℤ (𝓞 E) (z j * y) = d * B.repr y j := by
    intro j y
    conv_lhs => rw [← B.sum_repr y]
    simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_zsmul, hF0, smul_eq_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring
  have hN : ∀ x x' : 𝓞 E, (∀ y, Algebra.trace ℤ (𝓞 E) (x * y) = Algebra.trace ℤ (𝓞 E) (x' * y)) → x = x' := by
    intro x x' h
    apply B.ext_elem
    intro j
    have h2 := h (z j)
    rw [mul_comm x, mul_comm x', hF, hF] at h2
    exact mul_left_cancel₀ hd h2
  refine ⟨z, fun a j => hN _ _ fun y => ?_, hN _ _ fun y => ?_⟩
  · rw [mul_comm a, _root_.mul_assoc, hF, Finset.sum_mul]
    simp only [smul_mul_assoc, map_sum, map_zsmul, hF, smul_eq_mul]
    conv_lhs => rw [← B.sum_repr y]
    simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_zsmul, Finsupp.coe_finset_sum, Finset.sum_apply,
      Finsupp.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  · rw [Finset.sum_mul, map_sum]
    simp only [_root_.mul_assoc, hF]
    rw [← zsmul_eq_mul, map_zsmul, smul_eq_mul, Algebra.trace_eq_matrix_trace B, Matrix.trace, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply, mul_comm]
private theorem exists_eigSp_projector_sum_mem_and_discr_smul (E : Type) [Field E] [NumberField E] :
    ∃ (I : Type) (_ : Fintype I) (z b : I → 𝓞 E), ∀ (K W : Type) [Field K] [AddCommGroup W] [Module K W]
      (χ : 𝓞 E →+* K) (ρ : 𝓞 E →+* Module.End K W) (w : W),
      (∑ k, χ (z k) • ρ (b k) w) ∈ eigSp ρ χ ∧ (w ∈ eigSp ρ χ → ∑ k, χ (z k) • ρ (b k) w = ((discr E : ℤ) : K) • w) := by
  classical
  obtain ⟨z, hza, hzd⟩ := exists_trace_dual_integral_projector (RingOfIntegers.basis E)
    (Algebra.traceMatrix ℤ (RingOfIntegers.basis E)).adjugate (discr E) (discr_ne_zero E)
    (by rw [Matrix.adjugate_mul]; rfl)
  set B := RingOfIntegers.basis E
  refine ⟨_, inferInstance, z, B, ?_⟩
  intro K W _ _ _ χ ρ w
  have hB : ∀ a k, a * B k = ∑ j, B.repr (a * B k) j • B j := fun a k => (B.sum_repr (a * B k)).symm
  constructor
  · rw [mem_eigSp]
    intro a
    calc ρ a (∑ k, χ (z k) • ρ (B k) w) = ∑ k, χ (z k) • ρ (a * B k) w := by
          simp [map_sum, map_smul, map_mul, Module.End.mul_apply]
      _ = ∑ k, χ (z k) • ∑ j, ((B.repr (a * B k) j : ℤ) : K) • ρ (B j) w := by
          refine Finset.sum_congr rfl fun k _ => ?_
          conv_lhs => rw [hB a k]
          simp [map_sum, Int.cast_smul_eq_zsmul]
      _ = ∑ j, ∑ k, (((B.repr (a * B k) j : ℤ) : K) * χ (z k)) • ρ (B j) w := by
          simp only [Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          simp only [mul_comm]
      _ = ∑ j, χ (a * z j) • ρ (B j) w := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hza a j, map_sum, Finset.sum_smul]
          simp only [map_zsmul, zsmul_eq_mul, map_mul, map_intCast]
      _ = χ a • ∑ k, χ (z k) • ρ (B k) w := by
          simp [Finset.smul_sum, smul_smul, map_mul]
  · intro hw
    rw [mem_eigSp] at hw
    simp only [hw, smul_smul]
    rw [← Finset.sum_smul]
    simp only [← map_mul]
    rw [← map_sum, hzd, map_intCast]
section Val
variable {X : Scheme.{0}} {G : Over X} [GrpObj G] {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {E : Type} [AddCommGroup E] [Module Ω E] {M : LieModel G ξ E} {V L : Type} [CommRing V] [IsLocalRing V] [Field L]
  [Algebra V L] {z : Spec (CommRingCat.of V) ⟶ X} {EC : Type} [AddCommGroup EC] [Module L EC] [Module V EC]
  [IsScalarTower V L EC] {MC : LieModel G (Spec.map (CommRingCat.ofHom (algebraMap V L)) ≫ z) EC}
end Val
end RootFieldNumerics.RF.Fib
namespace RootFieldNumerics.RF
open Fib PositivityTheory.HtPt.Gh
private theorem mem_lat_of_specializes {X : Scheme.{0}} {G : Over X} [GrpObj G] {Ω : Type} [Field Ω]
    {ξ : Spec (CommRingCat.of Ω) ⟶ X} {E : Type} [AddCommGroup E] [Module Ω E] (M : LieModel G ξ E)
    (q q' : Cpt ξ) (hs : q'.1 ⤳ q.1) {e : E} (he : e ∈ M.lat q) : e ∈ M.lat q' := by
  have hreg : ∀ a ∈ regAt ξ q, a ∈ regAt ξ q' := by
    rintro a ⟨s, rfl⟩
    exact ⟨_, ProjectiveLinePlaces.genMap_specializes hs q'.2 q.2 s⟩
  have hψ : Spec.map (X.presheaf.stalkSpecializes hs) ≫ X.fromSpecStalk q.1 = X.fromSpecStalk q'.1 :=
    Scheme.SpecMap_stalkSpecializes_fromSpecStalk hs
  have hgen : ∀ (v : epsAt (X.fromSpecStalk q.1) ⟶ G) (x : E), M.Extends q x v →
      ∃ v' : epsAt (X.fromSpecStalk q'.1) ⟶ G, M.Extends q' x v' := by
    intro v x hv
    obtain ⟨hv1, hv2⟩ := hv
    have hφ : Spec.map (CommRingCat.ofHom (dualMap (X.presheaf.stalkSpecializes hs).hom)) ≫
        (epsAt (X.fromSpecStalk q.1)).hom = (epsAt (X.fromSpecStalk q'.1)).hom := by
      simp only [epsAt, Over.mk_hom]
      rw [← hψ, ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
      congr 2
      ext a <;> simp [dualMap] <;> first | rfl | exact map_zero _
    let φ : epsAt (X.fromSpecStalk q'.1) ⟶ epsAt (X.fromSpecStalk q.1) := Over.homMk _ hφ
    have hφl : φ.left = Spec.map (CommRingCat.ofHom (dualMap (X.presheaf.stalkSpecializes hs).hom)) := rfl
    refine ⟨φ ≫ v, ?_, ?_⟩
    · unfold IsTanAt at hv1 ⊢
      have key : Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom (X.presheaf.stalk q'.1)
          (X.presheaf.stalk q'.1) (X.presheaf.stalk q'.1)).toRingHom) ≫ φ.left =
          Spec.map (X.presheaf.stalkSpecializes hs) ≫ Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom
          (X.presheaf.stalk q.1) (X.presheaf.stalk q.1) (X.presheaf.stalk q.1)).toRingHom) := by
        rw [hφl, ← Spec.map_comp, ← Spec.map_comp]
        congr 1
        ext a <;> simp [dualMap] <;> first | rfl | exact map_zero _
      rw [Over.comp_left, ← Category.assoc, key, Category.assoc, hv1]
      let ψ : Over.mk (X.fromSpecStalk q'.1) ⟶ Over.mk (X.fromSpecStalk q.1) := Over.homMk _ hψ
      have h1 : ψ ≫ (1 : Over.mk (X.fromSpecStalk q.1) ⟶ G) = 1 := by
        exact MonObj.comp_one ψ
      have h2 := congrArg Over.Hom.left h1
      rw [Over.comp_left] at h2
      exact h2
    · rw [Over.comp_left, hφl, ← Category.assoc, ← Spec.map_comp, hv2]
      congr 2
      have hg : ∀ s, genMap ξ q' ((X.presheaf.stalkSpecializes hs).hom s) = genMap ξ q s :=
        fun s => ProjectiveLinePlaces.genMap_specializes hs q'.2 q.2 s
      ext a <;> simp [dualMap, hg] <;> first | rfl | exact (hg _).symm
  unfold LieModel.lat at he ⊢
  induction he using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, hv⟩ := hx
    obtain ⟨v', hv'⟩ := hgen v x hv
    exact Submodule.subset_span ⟨v', hv'⟩
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul a x _ hx =>
    exact Submodule.smul_mem _ (⟨a, hreg a a.2⟩ : regAt ξ q') hx
private theorem fibAt_mono' {X : Scheme.{0}} {G : Over X} [GrpObj G] {Ω : Type} [Field Ω]
    {ξ : Spec (CommRingCat.of Ω) ⟶ X} {E : Type} [AddCommGroup E] [Module Ω E] (M : LieModel G ξ E)
    {R : Type} [CommRing R] [IsLocalRing R] (z : Spec (CommRingCat.of R) ⟶ X) {C : Type} [Field C] [Algebra R C]
    {EC : Type} [AddCommGroup EC] [Module C EC] [Module R EC]
    (MC : LieModel G (Spec.map (CommRingCat.ofHom (algebraMap R C)) ≫ z) EC) (L1 L2 : Lat ξ E)
    (hL : ∀ h : genPt ξ ⤳ centre z, ∀ e ∈ L1 ⟨centre z, h⟩, e ∈ L2 ⟨centre z, h⟩) :
    M.fibAt L1 z MC ≤ M.fibAt L2 z MC := by
  apply Submodule.span_mono
  rintro w ⟨h, e, he, hw⟩
  exact ⟨h, e, hL h e he, hw⟩
end RootFieldNumerics.RF
end
end

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar.LieTangent
open RootFieldNumerics RootFieldNumerics.RF
open Fib PositivityTheory.HtPt.Gh
namespace RootFieldNumerics.RF
theorem _root_.solution : FibSandwich := by
  intro E _ _ _ H D l Xo c _ Y S Ω _ K _ J _ y 𝔐 V L _ _ _ _ _ _ _ p j z g MC ρC s σ b hj hact hσ hb
  have hξ : IsCptGen 𝔐.ξ := 𝔐.tie.gen
  have hc : genPt 𝔐.ξ ⤳ centre z := 𝔐.all _
  have hc' : genPt 𝔐.ξ ⤳ centre (Spec.map (CommRingCat.ofHom (algebraMap V L)) ≫ z) := 𝔐.all _
  have hspec : centre (Spec.map (CommRingCat.ofHom (algebraMap V L)) ≫ z) ⤳ centre z :=
    ProjectiveLinePlaces.centre_specializes z (algebraMap V L)
  have hemb : ∀ a, 𝔐.emb s a ∈ regAt 𝔐.ξ ⟨centre z, hc⟩ := by
    intro a
    obtain ⟨h, st, h1, -⟩ := hσ a
    exact ⟨st, h1⟩
  have hreg : ∀ a ∈ regAt 𝔐.ξ ⟨centre z, hc⟩, a ∈ regAt 𝔐.ξ ⟨_, hc'⟩ := by
    rintro a ⟨st, rfl⟩
    exact ⟨_, ProjectiveLinePlaces.genMap_specializes hspec hc' hc st⟩
  have hunit' : ∀ n : ℕ, n ≠ 0 → unitAt 𝔐.ξ ⟨_, hc'⟩ (n : Ω) := by
    intro n hn
    rw [unitAt_centre_iff hξ _ hc' n]
    exact isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 hn)
  have hnorm : ∀ n : ℤ, ‖j (n : L)‖ = ‖(n : ℚ_[(p : ℕ)])‖ := by
    intro n
    rw [map_intCast, ← map_intCast (algebraMap ℚ_[(p : ℕ)] ℂ_[(p : ℕ)]), norm_algebraMap']
  have hpnorm : ‖j ((p : ℕ) : L)‖ < 1 := by
    have := hnorm ((p : ℕ) : ℤ)
    push_cast at this
    rw [this]
    exact Padic.norm_p_lt_one
  have hpnu : ¬ IsUnit (((p : ℕ) : V)) := by
    rintro ⟨u, hu⟩
    have h1 : algebraMap V L ((u⁻¹ : Vˣ) : V) * ((p : ℕ) : L) = 1 := by
      rw [← map_natCast (algebraMap V L), ← map_mul, ← hu, Units.inv_mul, map_one]
    have h2 : ‖j (algebraMap V L ((u⁻¹ : Vˣ) : V))‖ ≤ 1 := (hj _).2 ⟨_, rfl⟩
    have h4 := congrArg (fun x => ‖j x‖) h1
    simp only [map_mul, norm_mul, map_one, norm_one] at h4
    nlinarith [norm_nonneg (j (algebraMap V L ((u⁻¹ : Vˣ) : V))), norm_nonneg (j ((p : ℕ) : L))]
  have hfib : InFibre 𝔐.ξ (p : ℕ) ⟨centre z, hc⟩ := by
    unfold InFibre
    rw [unitAt_centre_iff hξ z hc]
    exact hpnu
  have honly : ∀ p' ∈ S, InFibre 𝔐.ξ p' ⟨centre z, hc⟩ → p' = (p : ℕ) := by
    intro p' hp' hf
    by_contra hne
    exact Lat.not_inFibre_of_coprime _ ((Nat.coprime_primes p.2 (𝔐.S_prime p' hp')).2 (Ne.symm hne)) hfib hf
  have hnot' : ∀ p' ∈ S, ¬ InFibre 𝔐.ξ p' ⟨_, hc'⟩ := fun p' hp' hf => hf (hunit' p' (𝔐.S_prime p' hp').ne_zero)
  have hbq : 𝔐.V s ⟨centre z, hc⟩ = Submodule.span (regAt 𝔐.ξ ⟨centre z, hc⟩) (Set.range b) := hb.2
  have hbk : ∀ k, b k ∈ 𝔐.V s ⟨centre z, hc⟩ := fun k => by
    rw [hbq]
    exact Submodule.subset_span ⟨k, rfl⟩
  have hVS : (p : ℕ) ∈ S → 𝔐.V s ⟨centre z, hc⟩ = 𝔐.HT p s ⟨centre z, hc⟩ := by
    intro hpS
    unfold HodgeCpt.V Lat.patch
    rw [if_pos ⟨_, hpS, hfib⟩]
    apply le_antisymm
    · exact iInf_le_of_le (p : ℕ) (iInf_le_of_le hpS (iInf_le _ hfib))
    · exact le_iInf fun p' => le_iInf fun hp' => le_iInf fun hf => by rw [honly p' hp' hf]
  have hVnS : (p : ℕ) ∉ S → 𝔐.V s ⟨centre z, hc⟩ =
      𝔐.M.lat ⟨centre z, hc⟩ ⊓ (eigSp 𝔐.ρ (𝔐.emb s)).restrictScalars (regAt 𝔐.ξ ⟨centre z, hc⟩) := by
    intro hpS
    unfold HodgeCpt.V Lat.patch
    rw [if_neg]
    · rfl
    · rintro ⟨p', hp', hf⟩
      exact hpS (honly p' hp' hf ▸ hp')
  have hdiff : ∃ N : ℕ, N ≠ 0 ∧ (N : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E) :=
    ⟨Ideal.absNorm (differentIdeal ℤ (𝓞 E)), by
      rw [Ne, Ideal.absNorm_eq_zero_iff]
      exact differentIdeal_ne_bot, Ideal.absNorm_mem _⟩
  have hD : (p : ℕ) ∈ S → ∀ e ∈ 𝔐.M.htDual 𝔐.t.PP.L ((p : ℕ) ^ 𝔐.R p) 𝔐.ρ (𝔐.emb s) ⟨centre z, hc⟩,
      e ∈ 𝔐.M.lat ⟨_, hc'⟩ := fun hpS =>
    PositivityTheory.HtPt.Gh.htDual_le_lat 𝔐 hpS s ⟨centre z, hc⟩ ⟨_, hc'⟩ hspec hfib honly hnot' hemb
  have hVlat : ∀ e ∈ 𝔐.V s ⟨centre z, hc⟩, e ∈ 𝔐.M.lat ⟨_, hc'⟩ := by
    intro e he
    by_cases hpS : (p : ℕ) ∈ S
    · rw [hVS hpS] at he
      rcases s with τ | τ
      · obtain ⟨N, hN0, hNd⟩ := hdiff
        change e ∈ 𝔐.M.htW _ _ _ _ (differentIdeal ℤ (𝓞 E)) _ at he
        unfold LieModel.htW at he
        induction he using Submodule.span_induction with
        | mem x hx =>
          have h1 := hD hpS _ (hx.2 _ hNd)
          rw [map_natCast] at h1
          obtain ⟨hne, -, hinv⟩ := hunit' N hN0
          have h2 := Submodule.smul_mem _ (⟨_, hinv⟩ : regAt 𝔐.ξ ⟨_, hc'⟩) h1
          have h3 : ((N : Ω)⁻¹ * N) • x ∈ 𝔐.M.lat ⟨_, hc'⟩ := by
            rw [mul_smul]
            exact h2
          rwa [inv_mul_cancel₀ hne, one_smul] at h3
        | zero => exact zero_mem _
        | add x y _ _ hx hy => exact add_mem hx hy
        | smul a x _ hx => exact Submodule.smul_mem _ (⟨a, hreg a a.2⟩ : regAt 𝔐.ξ ⟨_, hc'⟩) hx
      · exact hD hpS e he
    · rw [hVnS hpS] at he
      exact mem_lat_of_specializes 𝔐.M ⟨centre z, hc⟩ ⟨_, hc'⟩ hspec he.1
  have hx0 : ∀ k, ∃ x : Fin g → L,
      𝔐.M.ValAt (Spec.map (CommRingCat.ofHom (algebraMap V L)) ≫ z) (b k) (MC.pt x) := by
    intro k
    obtain ⟨w, hw⟩ := (𝔐.M.exists_valAt_iff _ (b k)).2 ⟨hc', hVlat _ (hbk k)⟩
    obtain ⟨x, hx⟩ := MC.onto w hw.isTanAt
    exact ⟨x, hx ▸ hw⟩
  choose x hx using hx0
  have hspan : Submodule.span V (Set.range x) = 𝔐.M.fibAt (𝔐.V s) z MC := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact Submodule.subset_span ⟨hc, b k, hbk k, hx k⟩
    · apply Submodule.span_le.2
      rintro w ⟨h, e, he, hw⟩
      have hbq' : 𝔐.V s ⟨centre z, h⟩ = Submodule.span (regAt 𝔐.ξ ⟨centre z, h⟩) (Set.range b) := hb.2
      rw [hbq'] at he
      exact val_mem_span hξ h hc' hx he hw
  refine ⟨x, hx, ?_, ?_⟩
  · intro hpS hpd
    have hVq := hVnS hpS
    obtain ⟨I, _, zz, bb, hP⟩ := exists_eigSp_projector_sum_mem_and_discr_smul E
    have hdisc : IsUnit ((discr E : ℤ) : V) := by
      have hn : ‖j ((discr E : ℤ) : L)‖ = 1 := by
        rw [hnorm]
        refine le_antisymm (Padic.norm_int_le_one _) (not_lt.1 fun h => hpd ?_)
        exact_mod_cast Padic.norm_intCast_lt_one_iff.1 h
      have hne : ((discr E : ℤ) : L) ≠ 0 := by
        intro h0
        rw [h0, map_zero, norm_zero] at hn
        exact zero_ne_one hn
      obtain ⟨u, hu⟩ := RingHom.mem_range.1 ((hj (((discr E : ℤ) : L)⁻¹)).1 (by rw [map_inv₀, norm_inv, hn, inv_one]))
      have hmul : ((discr E : ℤ) : V) * u = 1 := by
        apply IsFractionRing.injective V L
        rw [map_mul, hu, map_intCast, map_one, mul_inv_cancel₀ hne]
      exact ⟨⟨_, u, hmul, by rw [mul_comm]; exact hmul⟩, rfl⟩
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      have hbk' := hbk k
      rw [hVq] at hbk'
      refine Submodule.mem_inf.2 ⟨Submodule.subset_span ⟨hc, b k, (Submodule.mem_inf.1 hbk').1, hx k⟩, ?_⟩
      exact val_eig hξ 𝔐.t.act.hom 𝔐.act hact hσ (Submodule.mem_inf.1 hbk').2 (hx k)
    · intro w hw
      obtain ⟨hw1, hw2⟩ := Submodule.mem_inf.1 hw
      have key : ∀ w ∈ 𝔐.M.fibAt 𝔐.M.lat z MC,
          (∑ k, ((algebraMap V L).comp σ) (zz k) • ρC (bb k) w) ∈ Submodule.span V (Set.range x) := by
        intro w hw
        induction hw using Submodule.span_induction with
        | mem w' hw' =>
          obtain ⟨h, e, he, hwe⟩ := hw'
          have hact2 : ∀ k, 𝔐.M.ValAt (Spec.map (CommRingCat.ofHom (algebraMap V L)) ≫ z) (𝔐.ρ (bb k) e)
              (MC.pt (ρC (bb k) w')) := by
            intro k
            haveI := 𝔐.t.act.hom (bb k)
            exact PositivityTheory.HtPt.Gh.valAt_act 𝔐.M MC (𝔐.t.act.act (bb k)) (𝔐.ρ (bb k)) (ρC (bb k)) (𝔐.act (bb k))
              (hact (bb k)) hwe
          have hsum := val_sum hc' Finset.univ (fun k => 𝔐.emb s (zz k) • 𝔐.ρ (bb k) e)
            (fun k => σ (zz k) • ρC (bb k) w') (fun k => val_smul hξ (hσ (zz k)) (hact2 k))
          have hmem : (∑ k, 𝔐.emb s (zz k) • 𝔐.ρ (bb k) e) ∈
              Submodule.span (regAt 𝔐.ξ ⟨centre z, hc⟩) (Set.range b) := by
            rw [← hbq, hVq]
            refine Submodule.mem_inf.2 ⟨?_, (hP Ω 𝔐.Li (𝔐.emb s) 𝔐.ρ e).1⟩
            refine Submodule.sum_mem _ fun k _ => ?_
            have h1 : 𝔐.ρ (bb k) e ∈ 𝔐.M.lat ⟨centre z, hc⟩ := by
              haveI := 𝔐.t.act.hom (bb k)
              exact lat_act 𝔐.M (𝔐.t.act.act (bb k)) (𝔐.ρ (bb k)) (𝔐.act (bb k)) he
            exact Submodule.smul_mem _ (⟨_, hemb (zz k)⟩ : regAt 𝔐.ξ ⟨centre z, hc⟩) h1
          have h5 := val_mem_span hξ hc hc' hx hmem hsum
          simpa [RingHom.comp_apply, algebraMap_smul] using h5
        | zero => simp
        | add w1 w2 _ _ h1 h2 =>
          simp only [map_add, smul_add, Finset.sum_add_distrib]
          exact add_mem h1 h2
        | smul a w _ h1 =>
          have h3 : ∀ k, ((algebraMap V L).comp σ) (zz k) • ρC (bb k) (a • w) =
              a • (((algebraMap V L).comp σ) (zz k) • ρC (bb k) w) := by
            intro k
            rw [LinearMap.map_smul_of_tower, smul_comm]
          simp only [h3, ← Finset.smul_sum]
          exact Submodule.smul_mem _ a h1
      have h1 := key w hw1
      rw [(hP L (Fin g → L) ((algebraMap V L).comp σ) ρC w).2 hw2] at h1
      rw [← map_intCast (algebraMap V L), algebraMap_smul] at h1
      obtain ⟨u, hu⟩ := hdisc.exists_left_inv
      have h2 := Submodule.smul_mem _ u h1
      rwa [smul_smul, hu, one_smul] at h2
  · intro hpS hfree κ κz hsand hκ
    let v : Valuation L NNReal := (NormedField.valuation (K := ℂ_[(p : ℕ)])).comap j
    have hv : v.Integers V := by
      refine ⟨IsFractionRing.injective V L, fun r => ?_, fun a ha => ?_⟩
      · show ‖j (algebraMap V L r)‖₊ ≤ 1
        rw [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one]
        exact (hj _).2 ⟨r, rfl⟩
      · have ha' : ‖j a‖ ≤ 1 := by
          have h0 : ‖j a‖₊ ≤ 1 := ha
          rwa [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one] at h0
        exact RingHom.mem_range.1 ((hj a).1 ha')
    have hvp : v ((p : ℕ) : L) < 1 := by
      show ‖j ((p : ℕ) : L)‖₊ < 1
      rw [← NNReal.coe_lt_coe, coe_nnnorm, NNReal.coe_one]
      exact hpnorm
    obtain ⟨t1, t2, -⟩ := PositivityTheory.HtPt.Gh.hodge_tate_free_sandwich E H D l Xo c _ _ Y S Ω K J y 𝔐 (p : ℕ) hpS κ hfree hsand
      L v V hv hvp z (Fin g → L) MC ρC s σ κz hact hσ hκ
    have hVq := hVS hpS
    have hDV : ∀ h : genPt 𝔐.ξ ⤳ centre z,
        ∀ e ∈ 𝔐.M.htDual 𝔐.t.PP.L ((p : ℕ) ^ 𝔐.R p) 𝔐.ρ (𝔐.emb s) ⟨centre z, h⟩, e ∈ 𝔐.V s ⟨centre z, h⟩ := by
      intro h e he
      change e ∈ 𝔐.V s ⟨centre z, hc⟩
      rw [hVq]
      rcases s with τ | τ
      · change e ∈ 𝔐.M.htW _ _ _ _ (differentIdeal ℤ (𝓞 E)) _
        unfold LieModel.htW
        change e ∈ Submodule.span _ _ at he
        refine Submodule.span_le.2 ?_ he
        intro e0 he0
        exact Submodule.subset_span ⟨he0.1, fun d _ =>
          Submodule.smul_mem _ (⟨_, hemb d⟩ : regAt 𝔐.ξ ⟨centre z, hc⟩) (Submodule.subset_span he0)⟩
      · exact he
    refine ⟨?_, fun d hd w hw => ?_⟩
    · rw [hspan]
      exact t1.trans (fibAt_mono' 𝔐.M z MC _ _ hDV)
    rw [hspan] at hw
    have hsd : σ d • w ∈ 𝔐.M.fibAt (𝔐.M.htDual 𝔐.t.PP.L ((p : ℕ) ^ 𝔐.R p) 𝔐.ρ (𝔐.emb s)) z MC := by
      rcases s with τ | τ
      · have hd' := hd rfl
        have hW2 : ∀ e ∈ 𝔐.M.htW 𝔐.t.PP.L ((p : ℕ) ^ 𝔐.R p) 𝔐.ρ (𝔐.emb (Sum.inl τ)) (differentIdeal ℤ (𝓞 E))
            ⟨centre z, hc⟩, 𝔐.emb (Sum.inl τ) d • e ∈
              𝔐.M.htDual 𝔐.t.PP.L ((p : ℕ) ^ 𝔐.R p) 𝔐.ρ (𝔐.emb (Sum.inl τ)) ⟨centre z, hc⟩ := by
          intro e he
          unfold LieModel.htW at he
          induction he using Submodule.span_induction with
          | mem e0 he0 => exact he0.2 d hd'
          | zero => simp
          | add e1 e2 _ _ h1 h2 =>
            rw [smul_add]
            exact add_mem h1 h2
          | smul a e1 _ h1 =>
            rw [Subring.smul_def, smul_comm]
            exact Submodule.smul_mem _ a h1
        induction hw using Submodule.span_induction with
        | mem w' hw' =>
          obtain ⟨h, e, he, hwe⟩ := hw'
          change e ∈ 𝔐.V (Sum.inl τ) ⟨centre z, hc⟩ at he
          rw [hVq] at he
          change e ∈ 𝔐.M.htW _ _ _ _ (differentIdeal ℤ (𝓞 E)) _ at he
          have he2 := hW2 e he
          exact Submodule.subset_span ⟨hc, _, he2, val_smul hξ (hσ d) hwe⟩
        | zero => simp
        | add w1 w2 _ _ h1 h2 =>
          rw [smul_add]
          exact add_mem h1 h2
        | smul a w1 _ h1 =>
          rw [smul_comm]
          exact Submodule.smul_mem _ a h1
      · have hw' : w ∈ 𝔐.M.fibAt (𝔐.M.htDual 𝔐.t.PP.L ((p : ℕ) ^ 𝔐.R p) 𝔐.ρ (𝔐.emb (Sum.inr τ))) z MC := by
          refine (fibAt_mono' 𝔐.M z MC _ _ (fun h e he => ?_)) hw
          change e ∈ 𝔐.V (Sum.inr τ) ⟨centre z, hc⟩ at he
          rw [hVq] at he
          exact he
        exact Submodule.smul_mem _ (σ d) hw'
    have h6 := t2 _ hsd
    rw [mul_smul]
    exact h6
end RootFieldNumerics.RF
