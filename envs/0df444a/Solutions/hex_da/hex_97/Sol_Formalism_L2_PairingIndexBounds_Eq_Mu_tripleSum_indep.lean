-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Eq.Mu.tripleSum_indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:46:15.853656+00:00
-- url     : https://prove2.me/submissions/7b22fc06-d1fb-4f70-b28c-4dddb1703664

import Definitions.hex_f9.hex_e0.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_SelfDualCovolume
import Definitions.hex_d0.hex_0a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_RepsProd
import Definitions.hex_78.hex_82.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_TripleSumIndependence_TripleSumIndep
import Theorems.hex_9c.hex_c8.Thm_Formalism_L2_PairingIndexBounds_Eq_Mu_sum_reps_eq
import Theorems.hex_4b.hex_89.Thm_Formalism_L2_PairingIndexBounds_Eq_Mu_tripleSum_eq
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_20.hex_05.Thm_Formalism_L2_Th1_H_CharacterSumTripleLemmas_sum_shift
import Theorems.hex_86.hex_00.Thm_Formalism_L2_Th1_H_Tri_tripleSum_eq
import Theorems.hex_26.hex_87.Thm_Formalism_L2_Th1_H_psiQuadratic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Classical
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq.Mu
open Formalism.L2.Th1.H
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {H : Sesq V} {α : V → ℂ} {Λ₁ Λ₂ Λ₃ : AddSubgroup V}
namespace Formalism.L2.PairingIndexBounds.Eq.Mu
theorem _root_.solution (hT : TripleData H α Λ₁ Λ₂ Λ₃)
    {S₂ S₂' S₃ S₃' : Finset V} (h2 : IsReps Λ₁ Λ₂ S₂) (h2' : IsReps Λ₁ Λ₂ S₂') (h3 : IsReps Λ₂ Λ₃ S₃)
    (h3' : IsReps Λ₂ Λ₃ S₃') : tripleSum H α Λ₁ S₂ S₃ = tripleSum H α Λ₁ S₂' S₃' := by
  have hq := (psiQuadratic V H α Λ₁ Λ₂ Λ₃ hT).2.2.2
  have hyy : ∀ z ∈ Λ₃, ∀ y ∈ Λ₂, ∀ u ∈ Λ₂, u ∈ Λ₁ → tf H α Λ₁ z (y + u) = tf H α Λ₁ z y := by
    intro z hz y hy u hu2 hu1
    unfold tf
    by_cases hc : z + y ∈ Λ₁
    · have hc' : z + (y + u) ∈ Λ₁ := by rw [← add_assoc]; exact Λ₁.add_mem hc hu1
      rw [if_pos hc', if_pos hc]
      have := hq z hz y hy hc 0 (AddSubgroup.zero_mem _) u (AddSubgroup.mem_inf.2 ⟨hu1, hu2⟩) 0
        (AddSubgroup.zero_mem _)
      simpa using this
    · have hc' : z + (y + u) ∉ Λ₁ := fun h => hc (by
        have := Λ₁.sub_mem h hu1; rwa [show z + (y + u) - u = z + y by abel] at this)
      rw [if_neg hc', if_neg hc]
  have hzz : ∀ z ∈ Λ₃, ∀ t ∈ Λ₃, t ∈ Λ₂ → ∀ y ∈ Λ₂, tf H α Λ₁ (z + t) y = tf H α Λ₁ z (y + t) := by
    intro z hz t ht3 ht2 y hy
    unfold tf
    rw [show z + t + y = z + (y + t) by abel]
    by_cases hc : z + (y + t) ∈ Λ₁
    · rw [if_pos hc, if_pos hc]
      have := hq z hz (y + t) (Λ₂.add_mem hy ht2) hc 0 (AddSubgroup.zero_mem _) 0 (AddSubgroup.zero_mem _) t
        (AddSubgroup.mem_inf.2 ⟨ht2, ht3⟩)
      simpa using this
    · rw [if_neg hc, if_neg hc]
  rw [tripleSum_eq, tripleSum_eq]
  calc ∑ z ∈ S₃, ∑ y ∈ S₂, tf H α Λ₁ z y = ∑ z ∈ S₃, ∑ y ∈ S₂', tf H α Λ₁ z y :=
        Finset.sum_congr rfl fun z hz => sum_reps_eq h2 h2' _ (fun y hy u hu hu1 => hyy z (h3.1 z hz) y hy u hu hu1)
    _ = ∑ z ∈ S₃', ∑ y ∈ S₂', tf H α Λ₁ z y := by
        refine sum_reps_eq h3 h3' _ ?_
        intro z hz t ht3 ht2
        rw [show ∑ y ∈ S₂', tf H α Λ₁ (z + t) y = ∑ y ∈ S₂', tf H α Λ₁ z (y + t) from
          Finset.sum_congr rfl fun y hy => hzz z hz t ht3 ht2 y (h2'.1 y hy)]
        exact CharacterSumTripleLemmas.sum_shift h2' (tf H α Λ₁ z) (fun x hx t' ht' ht1 => hyy z hz x hx t' ht' ht1) ht2
end Formalism.L2.PairingIndexBounds.Eq.Mu
