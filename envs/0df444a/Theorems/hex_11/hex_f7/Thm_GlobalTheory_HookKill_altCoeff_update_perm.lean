-- Prove2me | Theorems.hex_11.hex_f7.Thm_GlobalTheory_HookKill_altCoeff_update_perm
-- name    : GlobalTheory.HookKill.altCoeff_update_perm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:38:46.312439+00:00
-- url     : https://prove2.me/theorems/11f72afb-09d1-4fcd-a151-f92b648620aa
-- title:
--   Hook Kill: alt Coeff update perm
-- statement:
--   The Hook Kill construction uses the alt Coeff update perm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HookFunctionalPowerSumOther.lean#L26-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HookFunctionalPowerSumOther.lean#L26-L44

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_9e.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookFunctionalPowerSumOther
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

theorem GlobalTheory.HookKill.altCoeff_update_perm {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ} (n : ι → Fin N → ℕ)
    (τ : ι) (P : MvPolynomial (ι × Fin N) ℝ) (m : Fin N → ℕ) (π : Equiv.Perm (Fin N)) :
    altCoeff (Function.update n τ (m ∘ π)) P
      = ((Equiv.Perm.sign π : ℤ) : ℝ) * altCoeff (Function.update n τ m) P := by sorry
