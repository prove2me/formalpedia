-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_exists_complement_bbd645fd69a1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:22:45.714055+00:00
-- url     : https://prove2.me/submissions/608fa8cc-3448-4add-9b89-7a75a2d43d6b

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_3a.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_RayClassConeParametrization
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
theorem _root_.solution {𝔣 𝔞 : Ideal (𝓞 F)} (h𝔣 : 𝔣 ≠ ⊥) (h𝔞 : CoprimeTo F 𝔣 𝔞) :
    ∃ (𝔟 : Ideal (𝓞 F)) (x₀ : 𝓞 F), CoprimeTo F 𝔣 𝔟 ∧ x₀ ≠ 0 ∧ x₀ - 1 ∈ 𝔣 ∧ TotPos F (x₀ : F) ∧
      𝔞 * 𝔟 = Ideal.span {x₀} := by
  classical
  have h0 : 𝔞 ∈ nonZeroDivisors (Ideal (𝓞 F)) := mem_nonZeroDivisors_of_ne_zero h𝔞.1
  obtain ⟨h, hh, hp⟩ : ∃ h : ℕ, 0 < h ∧ (𝔞 ^ h).IsPrincipal := by
    refine ⟨Fintype.card (ClassGroup (𝓞 F)), Fintype.card_pos, ?_⟩
    have hmem : 𝔞 ^ Fintype.card (ClassGroup (𝓞 F)) ∈ nonZeroDivisors (Ideal (𝓞 F)) :=
      mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ h𝔞.1)
    have h1 : ClassGroup.mk0 ⟨𝔞 ^ Fintype.card (ClassGroup (𝓞 F)), hmem⟩ = 1 := by
      have e : (⟨𝔞 ^ Fintype.card (ClassGroup (𝓞 F)), hmem⟩ : nonZeroDivisors (Ideal (𝓞 F))) =
          ⟨𝔞, h0⟩ ^ Fintype.card (ClassGroup (𝓞 F)) := Subtype.ext (by simp)
      rw [e, map_pow, pow_card_eq_one]
    exact (ClassGroup.mk0_eq_one_iff hmem).1 h1
  obtain ⟨α, hα⟩ := hp.principal
  have hα' : 𝔞 ^ h = Ideal.span {α} := hα
  have hne : ∀ n : ℕ, 𝔞 ^ n ≠ ⊥ := fun n => pow_ne_zero n h𝔞.1
  have hα0 : α ≠ 0 := by
    rintro rfl
    exact hne h (by rw [hα']; simp)
  have hco : IsCoprime 𝔞 𝔣 := Ideal.isCoprime_iff_sup_eq.2 h𝔞.2
  have hsup : Ideal.span {α} ⊔ 𝔣 = ⊤ := by rw [← hα']; exact Ideal.isCoprime_iff_sup_eq.1 hco.pow_left
  obtain ⟨a, b, hb, hab⟩ := Ideal.mem_span_singleton_sup.1 (hsup ▸ Submodule.mem_top : (1 : 𝓞 F) ∈ Ideal.span {α} ⊔ 𝔣)
  haveI : Finite (𝓞 F ⧸ 𝔣) := Ideal.finiteQuotientOfFreeOfNeBot 𝔣 h𝔣
  have hu : IsUnit (Ideal.Quotient.mk 𝔣 α) := by
    refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk 𝔣 a) ?_
    have : Ideal.Quotient.mk 𝔣 b = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hb
    rw [mul_comm, ← map_mul, ← map_one (Ideal.Quotient.mk 𝔣), ← hab, map_add, this, add_zero]
  obtain ⟨u, hu⟩ := hu
  set e := Nat.card (𝓞 F ⧸ 𝔣)ˣ with he
  have he0 : 0 < e := Nat.card_pos
  have hpow : Ideal.Quotient.mk 𝔣 (α ^ (2 * e)) = 1 := by
    rw [map_pow, ← hu, pow_mul', ← Units.val_pow_eq_pow_val, pow_card_eq_one']
    simp
  refine ⟨𝔞 ^ (h * (2 * e) - 1), α ^ (2 * e), ⟨hne _, ?_⟩, pow_ne_zero _ hα0, ?_, ?_, ?_⟩
  · exact Ideal.isCoprime_iff_sup_eq.1 hco.pow_left
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hpow, map_one, sub_self]
  · intro σ
    have : σ ((α : F)) ≠ 0 := (map_ne_zero σ).2 (by simpa using hα0)
    have e1 : ((α ^ (2 * e) : 𝓞 F) : F) = (α : F) ^ (2 * e) := rfl
    rw [e1, map_pow]
    exact (even_two_mul e).pow_pos this
  · have hpos : 0 < h * (2 * e) := by positivity
    rw [← pow_succ', Nat.sub_add_cancel hpos, pow_mul, hα', Ideal.span_singleton_pow]
end GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
