-- Prove2me | solution 1 for GlobalTheory.KZ.H3.eichlerShimuraCocycle_eq_zero_of_closure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:15:02.785892+00:00
-- url     : https://prove2.me/submissions/9fa6e3c5-7e60-4eb9-a9fa-6aa0881b3314

import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_9e.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LiftApplyOfMemAdmissibleSubalgebra
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerShimuraCocyclesGammaOneGammaZeroFiniteDim
import Theorems.hex_d9.hex_0a.Thm_GlobalTheory_KZ_H3_polySlash_one_of_mem
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub



set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.KZ.H3 Matrix
open scoped MatrixGroups
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.H3
namespace GlobalTheory.KZ.H3
theorem _root_.solution (Γ : Subgroup SL(2, ℤ)) (w : ℕ) (z : GlobalTheory.HeckeFamilyMatrices.Z1 Γ w) (S : Set Γ)
    (hS : Subgroup.closure S = ⊤) (hz : ∀ s ∈ S, (z : Γ → Polynomial ℂ) s = 0) :
    (z : Γ → Polynomial ℂ) = 0 := by
  obtain ⟨hdeg, hco⟩ := z.2
  have hone : (z : Γ → Polynomial ℂ) 1 = 0 := by
    have h := hco 1 1
    rw [mul_one] at h
    have hid : GlobalTheory.HeckeFamilyMatrices.slP w (GlobalTheory.HeckeFamilyMatrices.mat (1 : Γ)) ((z : Γ → Polynomial ℂ) 1) = (z : Γ → Polynomial ℂ) 1 := by
      have : GlobalTheory.HeckeFamilyMatrices.mat ((1 : Γ) : SL(2, ℤ)) = 1 := by simp [GlobalTheory.HeckeFamilyMatrices.mat]
      rw [this]
      exact polySlash_one_of_mem w _ (hdeg 1)
    rw [hid] at h
    have : (z : Γ → Polynomial ℂ) 1 + (z : Γ → Polynomial ℂ) 1 - (z : Γ → Polynomial ℂ) 1 = 0 := by
      rw [← h]; ring
    simpa using this
  let K : Subgroup Γ :=
    { carrier := {γ | (z : Γ → Polynomial ℂ) γ = 0}
      mul_mem' := by
        intro a b ha hb
        show (z : Γ → Polynomial ℂ) (a * b) = 0
        rw [hco, ha.out, hb.out, map_zero, add_zero]
      one_mem' := hone
      inv_mem' := by
        intro a ha
        show (z : Γ → Polynomial ℂ) a⁻¹ = 0
        have h := hco a a⁻¹
        rw [mul_inv_cancel, hone, ha.out, map_zero, zero_add] at h
        exact h.symm }
  have hle : Subgroup.closure S ≤ K := (Subgroup.closure_le K).2 hz
  rw [hS] at hle
  funext γ
  exact hle (Subgroup.mem_top γ)
end GlobalTheory.KZ.H3
