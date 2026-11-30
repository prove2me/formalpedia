-- Prove2me | solution 1 for GlobalTheory.HookKill.alt_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:32:19.988261+00:00
-- url     : https://prove2.me/submissions/bbed47bc-6a43-4086-83ce-c7743cac8208

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_9e.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookFunctionalPowerSumOther
import Theorems.hex_71.hex_4f.Thm_GlobalTheory_HookKill_alt_swap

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
open GlobalTheory GlobalTheory.HookKill
variable {N : ℕ} (B : (Fin N → ℕ) → ℝ)
  (hB : ∀ (m : Fin N → ℕ) (π : Equiv.Perm (Fin N)), B (m ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℝ) * B m)
include hB
namespace GlobalTheory.HookKill
theorem _root_.solution (m : Fin N → ℕ) {a b : Fin N} (hab : a ≠ b) (h : m a = m b) : B m = 0 := by
  have h1 := alt_swap B hB m hab
  have h2 : m ∘ Equiv.swap a b = m := by
    funext x
    simp only [Function.comp, Equiv.swap_apply_def]
    split_ifs with h1 h2
    · rw [h1, h]
    · rw [h2, h]
    · rfl
  rw [h2] at h1
  linarith
end GlobalTheory.HookKill
