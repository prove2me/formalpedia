-- Prove2me | Theorems.hex_3a.hex_9b.Thm_GlobalTheory_FlagHook_HookPow_altCoeff_pw_mul
-- name    : GlobalTheory.FlagHook.HookPow.altCoeff_pw_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:34:02.893162+00:00
-- url     : https://prove2.me/theorems/3a9b92ce-0fce-4a54-95a6-63f3a2f9a00c
-- title:
--   Hook Pow: alt Coeff pw mul
-- statement:
--   The Hook Pow construction uses the alt Coeff pw mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HookFunctionalPowerSum.lean#L53-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HookFunctionalPowerSum.lean#L53-L80

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_9b.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookFunctionalPowerSum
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
open GlobalTheory GlobalTheory.FlagHook GlobalTheory.FlagHook.HookPow

theorem GlobalTheory.FlagHook.HookPow.altCoeff_pw_mul {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ} (n : ι → Fin N → ℕ)
    (τ : ι) (k : ℕ) (G : MvPolynomial (ι × Fin N) ℝ) :
    altCoeff n (pw N τ k * G) = ∑ c : Fin N, if k ≤ n τ c then
      altCoeff (Function.update n τ (Function.update (n τ) c (n τ c - k))) G else 0 := by sorry
