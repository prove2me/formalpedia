-- Prove2me | solution 1 for GlobalTheory.RecDict.comp_adelic_of_tower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:33:40.837642+00:00
-- url     : https://prove2.me/submissions/b4c56c29-50e5-4cdd-b262-58af6d087125

import Mathlib
import Definitions.hex_7e.hex_50.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_MarkSpec
import Definitions.hex_12.hex_99.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_Hat1
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_60.hex_4d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ComponentWModel
import Definitions.hex_2a.hex_85.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormLaws
import Definitions.hex_aa.hex_64.Def_Formalism_LocalToGlobal_ProjectiveLattices_VolProofs
import Definitions.hex_5c.hex_72.Def_Formalism_LocalToGlobal_ProjectiveLattices_DatProofs
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_53.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Landherr__ExistsNormTensor_9eff20d6b37353d0
import Definitions.hex_72.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryExistsWithPrescribedPartsStatement
import Definitions.hex_9e.hex_98.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicCompletionFractionalIdealDivisibleEqZero
import Definitions.hex_90.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicCompletionRationalPointsAndApproximation
import Definitions.hex_83.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ZeroMemLatOf
import Definitions.hex_ab.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsInverseUnitTower
import Definitions.hex_02.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_TypeFnPeriodExistModuliNonempty
import Definitions.hex_6c.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ComponentAttainedAtBaseFrame
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e3.hex_f9.Thm_GlobalTheory_AdLat_exists_adelic_matrix_of_tower
import Theorems.hex_dc.hex_a4.Thm_GlobalTheory_CMLattice_embAll_apply
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CMLattice.embAll_apply
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Semi
open scoped TensorProduct Topology
open GlobalTheory.RecDict
open GlobalTheory GlobalTheory.RecDict
open scoped Matrix nonZeroDivisors
namespace GlobalTheory.RecDict
theorem _root_.solution (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (n : ℕ)
    (c : E ≃ₐ[F] E) (G : Matrix (Fin n) (Fin n) E) (ξ : E) (hξ : ξ ≠ 0)
    (A B : Type) [AddCommGroup A] [Module (𝓞 E) A] [AddCommGroup B] [Module (𝓞 E) B]
    (EA : A → A → ℤ) (EB : B → B → ℤ) (io : A →ₗ[𝓞 E] (Fin n → E)) (hio : Function.Injective io)
    (Λ : Submodule (𝓞 E) (Fin n → E)) (φ : B ≃ₗ[𝓞 E] Λ)
    (hL : (LinearMap.range io).FG) (hLs : Submodule.span E (LinearMap.range io : Set (Fin n → E)) = ⊤)
    (hΛ : Λ.FG) (hΛs : Submodule.span E (Λ : Set (Fin n → E)) = ⊤)
    (hA : ∀ x y, ((EA x y : ℤ) : ℚ) = Algebra.trace ℚ E (ξ * ∑ a, ∑ b, io x a * G a b * c (io y b)))
    (hB : ∀ x y, ((EB x y : ℤ) : ℚ) =
      Algebra.trace ℚ E (ξ * ∑ a, ∑ b, (φ x : Fin n → E) a * G a b * c ((φ y : Fin n → E) b)))
    (f : ℕ → A →ₗ[𝓞 E] B)
    (h1 : ∀ n m : ℕ, 0 < n → 0 < m → ∀ a, ∃ e, f (n * m) a = f n a + n • e)
    (h2 : ∀ n : ℕ, 0 < n → (∀ a, (∃ e, f n a = n • e) ↔ ∃ e, a = n • e) ∧ ∀ a', ∃ a e, a' = f n a + n • e)
    (h3 : ∀ n : ℕ, 0 < n → ∀ a a', (n : ℤ) ∣ EB (f n a) (f n a') - EA a a') :
    ∃ g : GL (Fin n) (AdLat.RA F E),
      (g : Matrix (Fin n) (Fin n) (AdLat.RA F E)).mulVec '' (AdLat.hat F (LinearMap.range io : Set (Fin n → E))) =
        (AdLat.hat F (Λ : Set (Fin n → E))) ∧
      (∀ N : ℕ, 0 < N → ∀ a : A, ∃ w ∈ (AdLat.hat F (Λ : Set (Fin n → E))),
        (g : Matrix (Fin n) (Fin n) (AdLat.RA F E)) *ᵥ AdLat.fv F (io a) =
          AdLat.fv F (φ (f N a) : Fin n → E) + N • w) ∧
      ∀ x y, AdLat.hermA c G ((g : Matrix (Fin n) (Fin n) (AdLat.RA F E)) *ᵥ x)
        ((g : Matrix (Fin n) (Fin n) (AdLat.RA F E)) *ᵥ y) = AdLat.hermA c G x y := by
  let ψ : A ≃ₗ[𝓞 E] LinearMap.range io := LinearEquiv.ofInjective io hio
  have hψ : ∀ a, (ψ a : Fin n → E) = io a := fun a => rfl
  let f' : ℕ → (LinearMap.range io →ₗ[𝓞 E] Λ) := fun N => φ.toLinearMap ∘ₗ f N ∘ₗ ψ.symm.toLinearMap
  have hf' : ∀ N a, f' N (ψ a) = φ (f N a) := fun N a => by simp [f']
  obtain ⟨g, hg1, hg2, hg3⟩ := AdLat.exists_adelic_matrix_of_tower F E n (LinearMap.range io) Λ f' hL hLs hΛ hΛs
    (fun N m hN hm a => by
      obtain ⟨a, rfl⟩ := ψ.surjective a
      obtain ⟨e, he⟩ := h1 N m hN hm a
      exact ⟨φ e, by rw [hf', hf', he, map_add, map_nsmul]⟩)
    (fun N hN => by
      refine ⟨fun a => ?_, fun a' => ?_⟩
      · obtain ⟨a, rfl⟩ := ψ.surjective a
        rw [hf']
        constructor
        · rintro ⟨v, hv⟩
          obtain ⟨v, rfl⟩ := φ.surjective v
          obtain ⟨e, he⟩ := ((h2 N hN).1 a).1 ⟨v, φ.injective (by rw [hv, map_nsmul])⟩
          exact ⟨ψ e, by rw [he, map_nsmul]⟩
        · rintro ⟨v, hv⟩
          obtain ⟨v, rfl⟩ := ψ.surjective v
          obtain ⟨e, he⟩ := ((h2 N hN).1 a).2 ⟨v, ψ.injective (by rw [hv, map_nsmul])⟩
          exact ⟨φ e, by rw [he, map_nsmul]⟩
      · obtain ⟨b, rfl⟩ := φ.surjective a'
        obtain ⟨a, e, he⟩ := (h2 N hN).2 b
        exact ⟨ψ a, φ e, by rw [hf', ← map_nsmul, ← map_add, ← he]⟩)
  refine ⟨g, hg1, fun N hN a => ?_, ?_⟩
  · obtain ⟨w, hw, h⟩ := hg2 N hN (ψ a)
    exact ⟨w, hw, by rw [← hf', ← h, hψ]⟩
  let J : FractionalIdeal (𝓞 E)⁰ E := FractionalIdeal.spanSingleton _ ξ⁻¹ * FractionalIdeal.dual ℤ ℚ 1
  have hJ : ∀ z : E, (∀ s : 𝓞 E, ∃ k : ℤ, Algebra.trace ℚ E (ξ * ((s : E) * z)) = k) → z ∈ J := by
    intro z hz
    refine FractionalIdeal.mem_singleton_mul.2 ⟨ξ * z, ?_, by field_simp⟩
    rw [FractionalIdeal.mem_dual (one_ne_zero : (1 : FractionalIdeal (𝓞 E)⁰ E) ≠ 0)]
    intro a ha
    obtain ⟨s, rfl⟩ := (FractionalIdeal.mem_one_iff _).1 ha
    obtain ⟨k, hk⟩ := hz s
    refine ⟨k, ?_⟩
    rw [Algebra.traceForm_apply, eq_intCast, ← hk]
    congr 1
    change ξ * ((s : E) * z) = ξ * z * (s : E)
    ring
  have hsm : ∀ (s : 𝓞 E) (x y : Fin n → E), (∑ a, ∑ b, (s • x) a * G a b * c (y b)) =
      (s : E) * ∑ a, ∑ b, x a * G a b * c (y b) := by
    intro s x y
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    change ((s : E) * x a) * _ * _ = _
    ring
  refine hg3 c G J (fun x hx y hy => hJ _ fun s => ?_) (fun N hN x y => ?_)
  · obtain ⟨a, ha⟩ := φ.surjective ⟨x, hx⟩
    obtain ⟨b, hb⟩ := φ.surjective ⟨y, hy⟩
    refine ⟨EB (s • a) b, ?_⟩
    rw [hB, map_smul, ha, hb, ← hsm]
    rfl
  · obtain ⟨a, rfl⟩ := ψ.surjective x
    obtain ⟨b, rfl⟩ := ψ.surjective y
    rw [hf', hf', hψ, hψ]
    have hN' : (N : E) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    have hN'' : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    refine ⟨(N : E)⁻¹ * ((∑ i, ∑ j, (φ (f N a) : Fin n → E) i * G i j * c ((φ (f N b) : Fin n → E) j)) -
      ∑ i, ∑ j, io a i * G i j * c (io b j)), hJ _ fun s => ?_, ?_⟩
    · obtain ⟨k, hk⟩ := h3 N hN (s • a) b
      refine ⟨k, ?_⟩
      have hk' := congrArg (Int.cast : ℤ → ℚ) hk
      push_cast at hk'
      rw [hA, hB, map_smul, map_smul, map_smul, Submodule.coe_smul, hsm, hsm, ← map_sub] at hk'
      apply mul_left_cancel₀ hN''
      rw [← hk', ← nsmul_eq_mul, ← map_nsmul, nsmul_eq_mul]
      congr 1
      field_simp
    · rw [nsmul_eq_mul, mul_inv_cancel_left₀ hN', add_sub_cancel]
end GlobalTheory.RecDict
