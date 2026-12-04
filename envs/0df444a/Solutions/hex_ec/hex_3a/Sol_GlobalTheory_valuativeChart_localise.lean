-- Prove2me | solution 1 for GlobalTheory.valuativeChart_localise
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:09:09.321485+00:00
-- url     : https://prove2.me/submissions/4e678e2f-045f-4ea7-8126-85ab82f1e24e

import Mathlib
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_94.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIntegralClosureOfEssFiniteTypeIntDomain
import Definitions.hex_7e.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalDomainValuationCenter
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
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
open IsLocalRing GlobalTheory.Toroidal TensorProduct
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    ∀ (A B k : Type) [CommRing A] [CommRing B] [IsDomain B] [IsLocalRing B] [Algebra A B] [Field k]
      (φ : B →+* k) (V : ValuationSubring k) (C : Subalgebra A B), RingHom.ker φ = maximalIdeal B →
      Algebra.FiniteType A C → IsIntegrallyClosed C → (∀ c ∈ C, V.valuation (φ c) ≤ 1) →
      (∀ b : B, ∃ a ∈ C, ∃ s ∈ C, IsUnit s ∧ s * b = a) →
      ∃ (D : Type) (_ : CommRing D) (_ : IsDomain D) (_ : IsLocalRing D) (_ : Algebra A D) (ι : D →ₐ[A] B),
        IsIntegrallyClosed D ∧ Algebra.EssFiniteType A D ∧ Function.Injective ι ∧
        (∀ d, V.valuation (φ (ι d)) ≤ 1) ∧ (∀ d ∈ maximalIdeal D, V.valuation (φ (ι d)) < 1) ∧
        ∀ b : B, ∃ a s : D, IsUnit (ι s) ∧ ι s * b = ι a := by
  intro A B k _ _ _ _ _ _ φ V C hker hft hic hle hfrac
  let ψ : C →+* V := (φ.comp C.val.toRingHom).codRestrict V
    (fun c => (V.valuation_le_one_iff _).1 (hle c c.2))
  let p : Ideal C := (maximalIdeal V).comap ψ
  have hmem : ∀ c : C, c ∈ p ↔ V.valuation (φ c) < 1 := by
    intro c
    exact V.valuation_lt_one_iff (ψ c)
  haveI : p.IsPrime := Ideal.comap_isPrime _ _
  let D := Localization.AtPrime p
  haveI : IsDomain D := IsLocalization.isDomain_localization p.primeCompl_le_nonZeroDivisors
  have hval1 : ∀ y : p.primeCompl, V.valuation (φ (y : C)) = 1 := by
    intro y
    have h1 := hle (y : C) (y : C).2
    have h2 : ¬ V.valuation (φ (y : C)) < 1 := fun h => y.2 ((hmem _).2 h)
    exact le_antisymm h1 (not_lt.1 h2)
  have hunit : ∀ y : p.primeCompl, IsUnit (C.val (y : C)) := by
    intro y
    by_contra hnu
    have hm : ((y : C) : B) ∈ maximalIdeal B := (IsLocalRing.mem_maximalIdeal _).2 hnu
    rw [← hker, RingHom.mem_ker] at hm
    have := hval1 y
    rw [hm, map_zero] at this
    exact zero_ne_one this
  let ι : D →ₐ[A] B := IsLocalization.liftAlgHom (M := p.primeCompl) (S := D) (f := C.val) hunit
  have hιalg : ∀ c : C, ι (algebraMap C D c) = c := by
    intro c
    simp [ι, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  have hrep : ∀ d : D, ∃ c : C, ∃ s : p.primeCompl, ((s : C) : B) * ι d = c ∧
      d * algebraMap C D s = algebraMap C D c := by
    intro d
    obtain ⟨⟨c, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl d
    refine ⟨c, s, ?_, IsLocalization.mk'_spec _ _ _⟩
    have := (IsLocalization.lift_mk'_spec (M := p.primeCompl) (S := D) (hg := hunit) c
      (IsLocalization.lift hunit (IsLocalization.mk' D c s)) s).1 rfl
    simpa [ι, IsLocalization.liftAlgHom_apply] using this.symm
  have hvald : ∀ d : D, ∃ c : C, V.valuation (φ (ι d)) = V.valuation (φ c) ∧
      (d ∈ maximalIdeal D → c ∈ p) := by
    intro d
    obtain ⟨c, s, h1, h2⟩ := hrep d
    refine ⟨c, ?_, ?_⟩
    · rw [← h1, map_mul, Valuation.map_mul, hval1 s, one_mul]
    · intro hd
      have : algebraMap C D c ∈ maximalIdeal D := by
        rw [← h2]; exact Ideal.mul_mem_right _ _ hd
      have h3 : c ∈ (maximalIdeal D).under C := Ideal.mem_comap.2 this
      rwa [IsLocalization.AtPrime.comap_maximalIdeal D p] at h3
  refine ⟨D, inferInstance, inferInstance, inferInstance, inferInstance, ι, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isIntegrallyClosed_of_isLocalization D p.primeCompl p.primeCompl_le_nonZeroDivisors
  · infer_instance
  · show Function.Injective (IsLocalization.lift hunit : D → B)
    rw [IsLocalization.lift_injective_iff]
    intro x y
    constructor
    · intro h
      have := congrArg (IsLocalization.lift (S := D) hunit) h
      simpa [IsLocalization.lift_eq] using this
    · intro h
      rw [Subtype.ext (show (x : B) = y from h)]
  · intro d
    obtain ⟨c, hc, -⟩ := hvald d
    rw [hc]; exact hle c c.2
  · intro d hd
    obtain ⟨c, hc, hp⟩ := hvald d
    rw [hc]; exact (hmem c).1 (hp hd)
  · intro b
    obtain ⟨a, ha, s, hs, hu, hsb⟩ := hfrac b
    refine ⟨algebraMap C D ⟨a, ha⟩, algebraMap C D ⟨s, hs⟩, ?_, ?_⟩
    · rw [hιalg]; exact hu
    · rw [hιalg, hιalg]; exact hsb
end GlobalTheory
