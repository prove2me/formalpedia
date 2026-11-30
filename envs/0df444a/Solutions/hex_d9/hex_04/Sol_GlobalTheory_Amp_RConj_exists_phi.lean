-- Prove2me | solution 1 for GlobalTheory.Amp.RConj.exists_phi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:58:14.935752+00:00
-- url     : https://prove2.me/submissions/4dfbed9c-8c4f-4e97-9ee5-baded5a8ae55

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_c6.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContinuousUpperOff
import Definitions.hex_0a.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MapConjLebesgueCommonStabilizerNormalForm
import Theorems.hex_ef.hex_93.Thm_GlobalTheory_Amp_RConj_mul_star_mp
import Theorems.hex_1e.hex_33.Thm_GlobalTheory_Amp_RConj_inv_upper_gt
import Theorems.hex_ce.hex_69.Thm_GlobalTheory_Amp_RConj_inv_upper_diag
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_Amp_RConj_inv_upperIn_ne
import Theorems.hex_6c.hex_46.Thm_GlobalTheory_Amp_RConj_shearInv_mp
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
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.RConj
open GlobalTheory.Amp.Rad GlobalTheory.Amp.USplit
variable {k r : ℕ}
namespace GlobalTheory.Amp.RConj
theorem _root_.solution {j : ℕ} {β : Fin r → ℕ} (hβ : ∀ a b : Fin r, β a = β b → (a.val < j ↔ b.val < j))
    (σ : Equiv.Perm (Fin r)) (t : Fin r → ℂ) (s1 : ∀ a, (σ a).val < j ↔ a.val < j) (s2 : ∀ a, β (σ a) = β a)
    (s3 : ∀ a : Fin r, a.val < j → t a ≠ 0)
    (s4 : ∀ a a' : Fin r, a.val < j → a'.val < j → β a = β a' → ‖t a‖ = ‖t a'‖ ∧ (a < a' → σ a' < σ a)) :
    ∃ Φ : (UTin β → ℂ) → (UTin β → ℂ), MeasurePreserving Φ volume volume ∧ ∀ x a b, upperIn β (Φ x) a b =
      (if a.val < j ∧ b.val < j then (star (t a))⁻¹ * star ((upperIn β x)⁻¹ (σ b) (σ a)) * star (t b) else 0) +
        (if j ≤ a.val then upperIn β x a b else 0) := by
  have hb_of : ∀ p : UTin β, p.1.1.1.val < j → p.1.1.2.val < j := fun p h => (hβ _ _ p.2).mp h
  have hlt : ∀ p : UTin β, p.1.1.1.val < j → σ p.1.1.2 < σ p.1.1.1 :=
    fun p h => (s4 _ _ h (hb_of p h) p.2).2 p.1.2
  have hbeta : ∀ p : UTin β, β (σ p.1.1.2) = β (σ p.1.1.1) := fun p => by rw [s2, s2]; exact p.2.symm
  let τ : UTin β → UTin β := fun p =>
    if h : p.1.1.1.val < j then ⟨⟨(σ p.1.1.2, σ p.1.1.1), hlt p h⟩, hbeta p⟩ else p
  have hτ : Function.Injective τ := by
    intro p q hpq
    by_cases hp : p.1.1.1.val < j
    · by_cases hq : q.1.1.1.val < j
      · simp only [τ, dif_pos hp, dif_pos hq] at hpq
        have h1 := congrArg (fun u : UTin β => u.1.1) hpq
        simp only [Prod.mk.injEq] at h1
        apply Subtype.ext; apply Subtype.ext
        exact Prod.ext (σ.injective h1.2) (σ.injective h1.1)
      · simp only [τ, dif_pos hp, dif_neg hq] at hpq
        have h1 := congrArg (fun u : UTin β => u.1.1.1.val) hpq
        simp only at h1
        exact absurd (by rw [← h1]; exact (s1 _).mpr (hb_of p hp)) hq
    · by_cases hq : q.1.1.1.val < j
      · simp only [τ, dif_neg hp, dif_pos hq] at hpq
        have h1 := congrArg (fun u : UTin β => u.1.1.1.val) hpq
        simp only at h1
        exact absurd (by rw [h1]; exact (s1 _).mpr (hb_of q hq)) hp
      · simp only [τ, dif_neg hp, dif_neg hq] at hpq
        exact hpq
  let e : UTin β ≃ UTin β := Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτ)
  let A : UTin β → ℂ := fun p => -((star (t p.1.1.1))⁻¹ * star (t p.1.1.2))
  let F : UTin β → ℂ → ℂ := fun p z => if p.1.1.1.val < j then A p * star z else z
  have hF : ∀ p, MeasurePreserving (F p) volume volume := by
    intro p
    by_cases hp : p.1.1.1.val < j
    · have hb := hb_of p hp
      have hA : ‖A p‖ = 1 := by
        simp only [A, norm_neg, norm_mul, norm_inv, norm_star]
        rw [(s4 _ _ hp hb p.2).1]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (s3 _ hb))
      have hFp : F p = fun z => A p * star z := by funext z; simp only [F, if_pos hp]
      rw [hFp]; exact mul_star_mp hA
    · have hFp : F p = id := by funext z; simp only [F, if_neg hp, id]
      rw [hFp]; exact MeasurePreserving.id volume
  have hP : MeasurePreserving (fun y : UTin β → ℂ => fun p => y (e p)) volume volume := by
    have h0 := volume_preserving_arrowCongr' e.symm (MeasurableEquiv.refl ℂ) (MeasurePreserving.id volume)
    exact h0
  have hC : MeasurePreserving (fun w : UTin β → ℂ => fun p => F p (w p)) volume volume :=
    volume_preserving_pi hF
  have key : ∀ (w : UTin β → ℂ) (a b : Fin r), upperIn β w a b =
      if h : a < b then (if h' : β a = β b then w ⟨⟨(a, b), h⟩, h'⟩ else 0) else if a = b then 1 else 0 := by
    intro w a b; rfl
  refine ⟨fun x => fun p => F p (shearInv j β x (e p)), (hC.comp hP).comp (shearInv_mp j β), ?_⟩
  intro x a b
  have hdiag : ∀ c, (upperIn β x)⁻¹ c c = 1 := fun c => inv_upper_diag _ c
  have hgt : ∀ c d, d < c → (upperIn β x)⁻¹ c d = 0 := fun c d h => inv_upper_gt _ h
  beta_reduce
  rw [key]
  rcases lt_trichotomy a b with hab | rfl | hab
  · rw [dif_pos hab]
    by_cases hβab : β a = β b
    · rw [dif_pos hβab]
      by_cases ha : a.val < j
      · have hb : b.val < j := (hβ a b hβab).mp ha
        have hσ : (σ b).val < j := (s1 b).mpr hb
        simp only [F, e, Equiv.ofBijective_apply, τ, A, dif_pos ha, if_pos ha, shearInv, dif_pos hσ,
          if_pos hσ, if_pos (And.intro ha hb), if_neg (show ¬ j ≤ a.val by omega), star_neg, add_zero]
        ring
      · have hja : j ≤ a.val := by omega
        simp only [F, e, Equiv.ofBijective_apply, τ, dif_neg ha, if_neg ha, shearInv,
          if_neg (show ¬ (a.val < j ∧ b.val < j) from fun h => ha h.1), if_pos hja, zero_add]
        rw [key, dif_pos hab, dif_pos hβab]
    · rw [dif_neg hβab]
      have h1 : (upperIn β x)⁻¹ (σ b) (σ a) = 0 :=
        inv_upperIn_ne β x (by rw [s2, s2]; exact fun h => hβab h.symm)
      rw [h1, key, dif_pos hab, dif_neg hβab]; simp
  · rw [dif_neg (lt_irrefl _), if_pos rfl, hdiag]
    by_cases ha : a.val < j
    · rw [if_pos ⟨ha, ha⟩, if_neg (show ¬ j ≤ a.val by omega), star_one, mul_one,
        inv_mul_cancel₀ (star_ne_zero.mpr (s3 a ha)), add_zero]
    · rw [if_neg (fun h : a.val < j ∧ a.val < j => ha h.1), if_pos (show j ≤ a.val by omega), key,
        dif_neg (lt_irrefl _), if_pos rfl, zero_add]
  · rw [dif_neg (not_lt.mpr hab.le), if_neg (ne_of_gt hab)]
    have h2 : upperIn β x a b = 0 := by rw [key, dif_neg (not_lt.mpr hab.le), if_neg (ne_of_gt hab)]
    by_cases hj2 : a.val < j ∧ b.val < j
    · have h1 : (upperIn β x)⁻¹ (σ b) (σ a) = 0 := by
        by_cases hβab : β a = β b
        · exact hgt _ _ ((s4 b a hj2.2 hj2.1 hβab.symm).2 hab)
        · exact inv_upperIn_ne β x (by rw [s2, s2]; exact fun h => hβab h.symm)
      rw [h1, h2]; simp
    · rw [if_neg hj2, h2]; simp
end GlobalTheory.Amp.RConj
