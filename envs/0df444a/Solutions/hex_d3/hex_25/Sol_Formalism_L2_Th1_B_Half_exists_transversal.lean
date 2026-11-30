-- Prove2me | solution 1 for Formalism.L2.Th1.B.Half.exists_transversal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:01:59.909383+00:00
-- url     : https://prove2.me/submissions/51018f83-0c86-4d88-873d-26fbd28d9c70

import Mathlib
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_1c.hex_3b.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_ShiftAnalyticW
import Definitions.hex_9a.hex_d1.Def_Formalism_EllipticTorsion_FormalGroupPointsNoTorsion
import Definitions.hex_74.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementJ
import Definitions.hex_01.hex_87.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_NormXLeOneOfNotInKernel
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_49.hex_3d.Thm_Formalism_L2_Th1_E_TransW_Sim_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.B Formalism.L2.Th1.B.Half
open Formalism.L2.Th1.F (MulStable IsKerReps)
open Formalism.L2.Th1.E (Unif ptW px IntCurve)
open Formalism.L2.Th1.C (wpShift HasSecondLogDeriv)
open Formalism.ELL (InFormalGroupPoints)
namespace Formalism.L2.Th1.B.Half
theorem _root_.solution (M : Submodule ℤ ℂ) (A : Finset ℂ) :
    ∃ Sq : Finset ℂ, Sq ⊆ A ∧
      (∀ Q ∈ Sq, ∀ Q' ∈ Sq, (Q - Q' ∈ M ∨ Q + Q' ∈ M) → Q = Q') ∧
      (∀ c ∈ A, ∃ Q ∈ Sq, c - Q ∈ M ∨ c + Q ∈ M) := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp, by simp⟩
  | insert a A _ ih =>
    obtain ⟨Sq, h0, h1, h2⟩ := ih
    by_cases ha : ∃ Q ∈ Sq, a - Q ∈ M ∨ a + Q ∈ M
    · refine ⟨Sq, h0.trans (Finset.subset_insert _ _), h1, ?_⟩
      intro c hc
      rcases Finset.mem_insert.1 hc with rfl | hc
      · exact ha
      · exact h2 c hc
    · refine ⟨insert a Sq, Finset.insert_subset_insert _ h0, ?_, ?_⟩
      · intro Q hQ Q' hQ' h
        rcases Finset.mem_insert.1 hQ with rfl | hQs
        · rcases Finset.mem_insert.1 hQ' with rfl | hQ'
          · rfl
          · exact absurd ⟨Q', hQ', h⟩ ha
        · rcases Finset.mem_insert.1 hQ' with rfl | hQ'
          · refine absurd ⟨Q, hQs, ?_⟩ ha
            rcases h with h | h
            · left
              have := M.neg_mem h
              rwa [neg_sub] at this
            · right
              rwa [add_comm] at h
          · exact h1 Q hQs Q' hQ' h
      · intro c hc
        rcases Finset.mem_insert.1 hc with rfl | hc
        · exact ⟨c, Finset.mem_insert_self _ _, Or.inl (by simp)⟩
        · obtain ⟨Q, hQ, h⟩ := h2 c hc
          exact ⟨Q, Finset.mem_insert_of_mem hQ, h⟩
end Formalism.L2.Th1.B.Half
