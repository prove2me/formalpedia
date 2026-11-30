-- Prove2me | solution 1 for GlobalTheory.FlagHookShift.lower_hook_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:42:04.542603+00:00
-- url     : https://prove2.me/submissions/383eb21c-816a-4f51-9ecd-7be779c3b391

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_0d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookTranslationInvariant
import Theorems.hex_4d.hex_83.Thm_GlobalTheory_FlagHookShift_shiftE_eq_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset GlobalTheory.FlagHook Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagHookShift
namespace GlobalTheory.FlagHookShift
theorem _root_.solution {N k r : ℕ} (c : Fin N) (h0 : (c : ℕ) ≠ 0) (hr : (c : ℕ) ≠ r) :
    (if hookRho N k r c = 0 then 0
      else shiftE (Function.update (hookRho N k r) c (hookRho N k r c - 1))) = 0 ∨
    ((c : ℕ) + 1 = N ∧ (c : ℕ) < r) := by
  by_cases hc : (c : ℕ) + 1 < N
  · left
    split_ifs with h
    · rfl
    · have hne : (⟨c + 1, hc⟩ : Fin N) ≠ c := by
        intro e; have := congrArg Fin.val e; simp at this
      apply shiftE_eq_zero _ hne
      rw [Function.update_self, Function.update_of_ne hne]
      simp only [hookRho]
      split_ifs <;> first | contradiction | omega
  · have := c.2
    by_cases h2 : (c : ℕ) < r
    · right; omega
    · left
      rw [if_pos]
      simp only [hookRho]
      split_ifs <;> first | contradiction | omega
end GlobalTheory.FlagHookShift
