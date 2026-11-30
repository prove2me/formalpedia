-- Prove2me | solution 1 for GlobalTheory.FlagBasis.GramLift.flagVec_cases
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:48:28.7348+00:00
-- url     : https://prove2.me/submissions/76806046-c90e-4c02-ad98-75655045c516

import Mathlib
import Definitions.hex_3b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagLevelCharacterEqPsiDivN
import Definitions.hex_2e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagBasisLiftGramSignedPermutation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.DIV GlobalTheory.FlagBasis
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.FlagBasis GlobalTheory.FlagBasis.GramLift
open Formalism.L2.SG.Pf.unitaryCongruence
namespace GlobalTheory.FlagBasis.GramLift
theorem _root_.solution {V : Type} [AddCommGroup V] {ρ k : ℕ} (e0 f0 : Fin ρ → V) (z0 : V) (bw bwd : Fin k → V)
    (j : ℕ) (hj : j < 2 * ρ + k + 1) :
    (∃ a : Fin ρ, j = a.1 ∧ dualIdx ρ k j = 2 * ρ + k - a.1 ∧ flagVec e0 f0 z0 bw bwd j = e0 a) ∨
    (∃ l : Fin k, j = ρ + l.1 ∧ dualIdx ρ k j = ρ + (k - (l.1 + 1)) ∧
      flagVec e0 f0 z0 bw bwd j = bw l + bwd l.rev) ∨
    (j = ρ + k ∧ dualIdx ρ k j = ρ + k ∧ flagVec e0 f0 z0 bw bwd j = z0) ∨
    (∃ a : Fin ρ, j = 2 * ρ + k - a.1 ∧ dualIdx ρ k j = a.1 ∧ flagVec e0 f0 z0 bw bwd j = f0 a) := by
  by_cases h1 : j < ρ
  · refine Or.inl ⟨⟨j, h1⟩, rfl, ?_, ?_⟩
    · unfold dualIdx; rw [if_pos h1]
    · unfold flagVec; rw [dif_pos h1]
  by_cases h2 : j - ρ < k
  · refine Or.inr (Or.inl ⟨⟨j - ρ, h2⟩, ?_, ?_, ?_⟩)
    · show j = ρ + (j - ρ); omega
    · show dualIdx ρ k j = ρ + (k - (j - ρ + 1)); unfold dualIdx; split_ifs <;> omega
    · unfold flagVec; rw [dif_neg h1, dif_pos h2]
  by_cases h3 : j = ρ + k
  · refine Or.inr (Or.inr (Or.inl ⟨h3, ?_, ?_⟩))
    · unfold dualIdx; split_ifs <;> omega
    · unfold flagVec; rw [dif_neg h1, dif_neg h2, if_pos h3]
  have h4 : 2 * ρ + k - j < ρ := by omega
  refine Or.inr (Or.inr (Or.inr ⟨⟨2 * ρ + k - j, h4⟩, ?_, ?_, ?_⟩))
  · show j = 2 * ρ + k - (2 * ρ + k - j); omega
  · show dualIdx ρ k j = 2 * ρ + k - j; unfold dualIdx; split_ifs <;> omega
  · unfold flagVec; rw [dif_neg h1, dif_neg h2, if_neg h3, dif_pos h4]
end GlobalTheory.FlagBasis.GramLift
