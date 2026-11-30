-- Prove2me | solution 1 for GlobalTheory.TameSurj.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:26:18.769181+00:00
-- url     : https://prove2.me/submissions/12784eae-5d5a-4db4-86bc-b2269e0972ec

import Mathlib
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_19.hex_c2.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_RingHomOfBaseOrderToFraction
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_80.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootEqOfClose
import Definitions.hex_85.hex_75.Def_ReciprocityTheory_ClassFieldTheory_GlobalClassField_IsFrobAtMulOfMemInertiaGroup
import Definitions.hex_e8.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteGaloisInertiaLiftsAbsoluteInertiaRat
import Definitions.hex_a8.hex_23.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemOfInteger
import Definitions.hex_45.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InertiaActsOnTameRoot
import Theorems.hex_0f.hex_e7.Thm_GlobalTheory_TameSurj_inert_val_of_le
import Theorems.hex_59.hex_04.Thm_GlobalTheory_TameSurj_exists_tau
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4b.hex_38.Thm_GlobalTheory_InertiaLift_exists_mem_Ine_lift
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
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2
open GlobalTheory GlobalTheory.TameSurj
variable {Ω : Type} [Field Ω]
open Polynomial
namespace GlobalTheory.TameSurj
theorem _root_.solution : ∀ {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (A : ValuationSubring Ω) (P : HeightOneSpectrum (𝓞 E)), IsPlaceOver A P → ∀ (m : ℕ), 0 < m → ((m : ℕ) : 𝓞 E) ∉ P.asIdeal → ∀ (ϖ : 𝓞 E), ϖ ∈ P.asIdeal → ϖ ∉ P.asIdeal ^ 2 → ∀ π : Ω, π ^ m = algebraMap E Ω (ϖ : E) → ∀ ζ : Ω, ζ ^ m = 1 → ∃ σ ∈ Ine (F := E) A, σ π = ζ * π := by
  intro E Ω _ _ _ _ _ A P hA m hm hmP ϖ hϖ hϖ2 π hπ ζ hζ
  classical
  haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed E
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap E Ω).injective
  have hm0 : m ≠ 0 := hm.ne'
  have hmv : ¬ A.valuation (m : Ω) < 1 := by
    have := (hA (m : 𝓞 E)).not.mpr hmP
    simpa using this
  have hϖ0 : (ϖ : E) ≠ 0 := by
    intro h
    apply hϖ2
    rw [show ϖ = 0 from RingOfIntegers.ext (by simpa using h)]
    exact zero_mem _
  let f : E[X] := X ^ m - C (ϖ : E)
  have hf0 : f ≠ 0 := X_pow_sub_C_ne_zero hm _
  let M : IntermediateField E Ω := IntermediateField.adjoin E (f.rootSet Ω)
  haveI : IsSplittingField E M f := IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  haveI : FiniteDimensional E M := IsSplittingField.finiteDimensional M f
  haveI : IsGalois E M := IsGalois.of_separable_splitting_field (p := f)
    (separable_X_pow_sub_C _ (by exact_mod_cast hm0) hϖ0)
  haveI : NumberField M := NumberField.of_module_finite E M
  have hroot : ∀ r : Ω, r ^ m = algebraMap E Ω ϖ → r ∈ M := fun r hr =>
    IntermediateField.subset_adjoin _ _ (by
      rw [mem_rootSet]
      exact ⟨hf0, by simp [f, hr]⟩)
  have hπ0 : π ≠ 0 := by
    rintro rfl
    rw [zero_pow hm0, eq_comm, map_eq_zero_iff _ (algebraMap E Ω).injective] at hπ
    exact hϖ0 hπ
  let πM : M := ⟨π, hroot π hπ⟩
  have hζM : ζ ∈ M := by
    have h1 : ζ * π ∈ M := hroot _ (by rw [mul_pow, hζ, one_mul, hπ])
    have := M.div_mem h1 (hroot π hπ)
    rwa [mul_div_cancel_right₀ _ hπ0] at this
  let ζM : M := ⟨ζ, hζM⟩
  haveI : (primeOf (L := M) A).LiesOver P.asIdeal := by
    constructor
    ext x
    rw [Ideal.under_def, Ideal.mem_comap, mem_primeOf, ← hA x]
    rfl
  have hπv : A.valuation π < 1 := by
    by_contra h
    have h1 : 1 ≤ A.valuation π ^ m := one_le_pow₀ (not_lt.mp h)
    rw [← Valuation.map_pow, hπ] at h1
    exact not_lt.mpr h1 ((hA ϖ).mpr hϖ)
  have hπM : πM ^ m = algebraMap E M ϖ := Subtype.ext (by simpa using hπ)
  have hπM0 : πM ≠ 0 := fun h => hπ0 (congrArg Subtype.val h)
  have hgen : ∀ τ : M ≃ₐ[E] M, τ πM = πM → (∀ η : M, η ^ m = 1 → τ η = η) → τ = 1 := by
    intro τ h1 h2
    ext ⟨x, hx⟩
    show (τ ⟨x, hx⟩ : Ω) = x
    induction hx using IntermediateField.adjoin_induction with
    | mem y hy =>
      rw [mem_rootSet] at hy
      have hy' : y ^ m = algebraMap E Ω ϖ := by
        have := hy.2
        simp only [f, map_sub, map_pow, aeval_X, aeval_C] at this
        exact sub_eq_zero.mp this
      let yM : M := ⟨y, hroot y hy'⟩
      have hη : (yM / πM) ^ m = 1 := by
        rw [div_pow, hπM, div_eq_one_iff_eq (by rw [← hπM]; exact pow_ne_zero _ hπM0)]
        exact Subtype.ext (by simpa using hy')
      have e : yM = (yM / πM) * πM := by rw [div_mul_cancel₀ _ hπM0]
      change ((τ yM : M) : Ω) = y
      rw [e, map_mul, h2 _ hη, h1, ← e]
    | algebraMap y =>
      have := τ.commutes y
      exact congrArg Subtype.val this
    | add y z hy hz ihy ihz =>
      change ((τ ((⟨y, hy⟩ : M) + ⟨z, hz⟩) : M) : Ω) = y + z
      rw [map_add, IntermediateField.coe_add, ihy, ihz]
    | inv y hy ih =>
      change ((τ ((⟨y, hy⟩ : M)⁻¹) : M) : Ω) = y⁻¹
      rw [map_inv₀, IntermediateField.coe_inv, ih]
    | mul y z hy hz ihy ihz =>
      change ((τ ((⟨y, hy⟩ : M) * ⟨z, hz⟩) : M) : Ω) = y * z
      rw [map_mul, IntermediateField.coe_mul, ihy, ihz]
  have hζM1 : ζM ^ m = 1 := Subtype.ext (by simpa using hζ)
  obtain ⟨τ, hτ, hτπ⟩ := exists_tau (L := M) A P m hmv ϖ hϖ2 πM hπM hπM0 hπv hgen ζM hζM1
  obtain ⟨σ, hσ, hσx⟩ := GlobalTheory.InertiaLift.exists_mem_Ine_lift A M τ (fun x hx => inert_val_of_le hτ x hx)
  refine ⟨σ, hσ, ?_⟩
  have := hσx πM
  rw [hτπ] at this
  exact this
end GlobalTheory.TameSurj
