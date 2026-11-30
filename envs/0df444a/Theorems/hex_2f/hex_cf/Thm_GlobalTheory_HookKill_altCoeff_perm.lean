-- Prove2me | Theorems.hex_2f.hex_cf.Thm_GlobalTheory_HookKill_altCoeff_perm
-- name    : GlobalTheory.HookKill.altCoeff_perm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:38:34.671824+00:00
-- url     : https://prove2.me/theorems/2fcf1dd5-8127-455a-ba66-0f26ee7ea32f
-- title:
--   Hook Kill: alt Coeff perm
-- statement:
--   The Hook Kill construction uses the alt Coeff perm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HookFunctionalPowerSumOther.lean#L9-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HookFunctionalPowerSumOther.lean#L9-L24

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

theorem GlobalTheory.HookKill.altCoeff_perm {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ} (n : ι → Fin N → ℕ)
    (π : ι → Equiv.Perm (Fin N)) (P : MvPolynomial (ι × Fin N) ℝ) :
    altCoeff (fun t => n t ∘ π t) P
      = (∏ t, ((Equiv.Perm.sign (π t) : ℤ) : ℝ)) * altCoeff n P := by sorry
