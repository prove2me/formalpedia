-- Prove2me | solution 1 for GlobalTheory.TorsionZero.card_zeros_le_of_growth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:36:59.944391+00:00
-- url     : https://prove2.me/submissions/3c7d81a3-9a8a-48d4-9d19-136076f10e3f

import Mathlib
import Definitions.hex_b9.hex_40.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SectionsHaveFiniteDimension
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_6c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsMulMemAdjoinOfMemPowRange
import Definitions.hex_96.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_RingKrullDimQuotientLeOne
import Definitions.hex_ba.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsSectionRing
import Definitions.hex_c8.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_RingKrullDimOfEtaleMvPolynomial
import Definitions.hex_12.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsIntegralOfIsAbelianSchemeField
import Definitions.hex_2a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_CardZerosOnTorsionCosetLe
import Definitions.hex_3b.hex_04.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_MulAPullbackIsoPowSqSymmetricAbelianVarietyStatement
import Definitions.hex_7e.hex_00.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CardZerosOnTorsionLeOfSymmetricVeryAmple
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_94.hex_70.Thm_GlobalTheory_AbLaw_SecOn_finite
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_b5.hex_71.Thm_GlobalTheory_Descent_finite
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_b5.hex_46.Thm_GlobalTheory_TorsionZero_aeval_mul_of_isHomogeneous
import Theorems.hex_13.hex_4d.Thm_GlobalTheory_TorsionZero_map_eq_pow_mul
import Theorems.hex_c2.hex_bf.Thm_GlobalTheory_TorsionZero_mem_subGrading
import Theorems.hex_4d.hex_b1.Thm_GlobalTheory_TorsionZero_nonempty_gradedAlgebra_subGrading
import Theorems.hex_19.hex_9f.Thm_GlobalTheory_TorsionZero_ringKrullDim_cone
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_02.hex_90.Thm_GlobalTheory_graded_bezout_bound
import Theorems.hex_c3.hex_86.Thm_GlobalTheory_isIntegral_adjoin_of_mul_pow_mem
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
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
noncomputable section
open GlobalTheory GlobalTheory.TorsionZero
open MvPolynomial
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
namespace GlobalTheory.TorsionZero
theorem _root_.solution [IsAlgClosed K] [IsDomain R] (𝒜 : ℕ → Submodule K R) [GradedAlgebra 𝒜]
    {m g N B d a : ℕ} (hg : 1 ≤ g) (hN : 1 ≤ N) (x : Fin m → R) (hx : ∀ j, x j ∈ 𝒜 N)
    (hform : ∀ e, ∀ y ∈ 𝒜 (N * e), ∀ i, ∃ (n : ℕ) (G : MvPolynomial (Fin m) K),
      G.IsHomogeneous (n + e) ∧ y * x i ^ n = aeval x G)
    {C : Type} [CommRing C] [IsDomain C] [Algebra K C] (r : Fin m → C) (i₀ : Fin m) (hi₀ : r i₀ = 1)
    (hx₀ : x i₀ ≠ 0)
    (hr : Function.Surjective (aeval r : MvPolynomial (Fin m) K →ₐ[K] C))
    (hrel : ∀ n (G : MvPolynomial (Fin m) K), G.IsHomogeneous n → (aeval x G = 0 ↔ aeval r G = 0))
    (hC : ringKrullDim C = g)
    (hfin : ∀ e, 1 ≤ e → Module.Finite K (𝒜 (N * e)) ∧ Module.finrank K (𝒜 (N * e)) ≤ (B * e) ^ g)
    (s : R) (hs : s ∈ 𝒜 (N * d)) (hs0 : s ≠ 0) {ι : Type} [Finite ι] (f : ι → R)
    (hf : ∀ j, f j ∈ 𝒜 (N * a)) {Pt : Type} (ev : Pt → (R →ₐ[K] K))
    (hcov : ∀ p, ∃ i, ev p (x i) ≠ 0)
    (hpt : ∀ (v : Fin m → K) (i : Fin m), v i = 1 →
      (∀ n (G : MvPolynomial (Fin m) K), G.IsHomogeneous n → aeval x G = 0 → aeval v G = 0) →
      ∃ p, ev p (x i) ≠ 0 ∧ ∀ j, ev p (x j) = v j * ev p (x i))
    (hsep : ∀ p q (c : K), (∀ j, ev p (x j) = c * ev q (x j)) → p = q)
    (Z : Set Pt) (hZ : Z.Finite) (hZf : ∀ p, p ∈ Z ↔ ∀ j, ev p (f j) = 0) :
    Nat.card {p : Pt // p ∈ Z ∧ ev p s = 0} ≤ B ^ g * g.factorial * d * a ^ (g - 1) := by
  classical
  let S : Set R := Set.range x ∪ ({s} ∪ Set.range f)
  have hS : ∀ y ∈ S, ∃ e, y ∈ 𝒜 (N * e) := by
    rintro y (⟨j, rfl⟩ | rfl | ⟨j, rfl⟩)
    · exact ⟨1, by simpa using hx j⟩
    · exact ⟨d, hs⟩
    · exact ⟨a, hf j⟩
  have hSfin : S.Finite := (Set.finite_range x).union ((Set.finite_singleton s).union (Set.finite_range f))
  obtain ⟨inst⟩ := nonempty_gradedAlgebra_subGrading 𝒜 hN S hS
  set T := Algebra.adjoin K S with hT
  set ℬ := subGrading 𝒜 N T with hℬ
  let x' : Fin m → T := fun j => ⟨x j, Algebra.subset_adjoin (Or.inl ⟨j, rfl⟩)⟩
  let s' : T := ⟨s, Algebra.subset_adjoin (Or.inr (Or.inl rfl))⟩
  let f' : ι → T := fun j => ⟨f j, Algebra.subset_adjoin (Or.inr (Or.inr ⟨j, rfl⟩))⟩
  have hx' : ∀ j, x' j ∈ ℬ 1 := fun j => by
    rw [hℬ, mem_subGrading]
    simpa using hx j
  have hval : ∀ G : MvPolynomial (Fin m) K, ((aeval x' G : T) : R) = aeval x G := fun G =>
    comp_aeval_apply x' T.val G
  have hform' : ∀ e, ∀ y ∈ ℬ e, ∀ i, ∃ (n : ℕ) (G : MvPolynomial (Fin m) K),
      G.IsHomogeneous (n + e) ∧ y * x' i ^ n = aeval x' G := fun e y hy i => by
    obtain ⟨n, G, hG, h⟩ := hform e y hy i
    exact ⟨n, G, hG, Subtype.ext (by rw [hval, ← h]; rfl)⟩
  haveI : Algebra.FiniteType K T := Algebra.FiniteType.adjoin_of_finite hSfin
  haveI : Algebra.IsIntegral (Algebra.adjoin K (Set.range x')) T := ⟨fun y => by
    induction y using DirectSum.Decomposition.inductionOn ℬ with
    | zero => exact isIntegral_zero
    | @homogeneous e y =>
      refine isIntegral_adjoin_of_mul_pow_mem K T ℬ m x' hx' ⟨i₀, fun h => hx₀ (congrArg Subtype.val h)⟩ e y y.2 fun i => ?_
      obtain ⟨n, G, -, h⟩ := hform' e y y.2 i
      refine ⟨n, ?_⟩
      rw [h, Algebra.adjoin_range_eq_range_aeval]
      exact ⟨G, rfl⟩
    | add a b ha hb => exact ha.add hb⟩
  haveI : Algebra.FiniteType (Algebra.adjoin K (Set.range x')) T :=
    Algebra.FiniteType.of_restrictScalars_finiteType K _ _
  have hdim : ringKrullDim T = (g + 1 : ℕ) :=
    ringKrullDim_cone ℬ hx' r i₀ hi₀ hr (fun n G hG => by
      rw [← hrel n G hG, ← hval]
      exact ⟨fun h => by rw [h]; rfl, fun h => Subtype.ext h⟩) g hC
  haveI : Finite {p : Pt // p ∈ Z ∧ ev p s = 0} :=
    (hZ.subset (fun p hp => hp.1 : {p | p ∈ Z ∧ ev p s = 0} ⊆ Z)).to_subtype
  let E := (Finite.equivFin {p : Pt // p ∈ Z ∧ ev p s = 0}).symm
  refine graded_bezout_bound K T ℬ m g B d a x' s' (Set.range f') hg hx' Algebra.IsIntegral.finite hdim
    (fun e he => ?_) hs (fun h => hs0 (congrArg Subtype.val h)) ?_
    ⟨(fun p => (ev p).comp T.val) '' Z, hZ.image _, fun φ hφ hφf => ?_⟩ _
    (fun j => (ev (E j).1).comp T.val) (fun j => hcov _) (fun j => ⟨(E j).2.2, ?_⟩) ?_
  · obtain ⟨h1, h2⟩ := hfin e he
    refine le_trans ?_ h2
    refine LinearMap.finrank_le_finrank_of_injective
      (f := T.val.toLinearMap.restrict (p := ℬ e) (q := 𝒜 (N * e)) fun y hy => hy) fun y z h => ?_
    have h3 := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext h3)
  · rintro _ ⟨j, rfl⟩
    exact hf j
  · obtain ⟨i, hi⟩ := hφ
    obtain ⟨p, hp, hp'⟩ := hpt (fun j => φ (x' j) * (φ (x' i))⁻¹) i (mul_inv_cancel₀ hi)
      fun n G hG h => by
        have h0 : aeval x' G = 0 := Subtype.ext (by rw [hval, h]; rfl)
        rw [aeval_mul_of_isHomogeneous _ _ hG, ← comp_aeval_apply, h0, map_zero, zero_mul]
    have hc : ∀ e, ∀ y ∈ ℬ e, φ y = (φ (x' i) * (ev p (x i))⁻¹) ^ e * (ev p).comp T.val y :=
      fun e y hy => by
        obtain ⟨n, G, hG, h⟩ := hform' e y hy i
        refine map_eq_pow_mul (fun j => ?_) hi hG h
        change _ = ev p (x j) * _
        rw [hp' j]
        field_simp
    refine ⟨_, ⟨p, (hZf p).2 fun j => ?_, rfl⟩, _, hc⟩
    have h1 := hc a (f' j) (hf j)
    rw [hφf _ ⟨j, rfl⟩] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left (pow_ne_zero _ (mul_ne_zero hi (inv_ne_zero hp)))
  · rintro _ ⟨l, rfl⟩
    exact (hZf _).1 (E j).2.1 l
  · rintro j j' ⟨c, hc⟩
    refine E.injective (Subtype.ext (hsep _ _ c fun l => ?_).symm)
    simpa using hc 1 _ (hx' l)
end GlobalTheory.TorsionZero
