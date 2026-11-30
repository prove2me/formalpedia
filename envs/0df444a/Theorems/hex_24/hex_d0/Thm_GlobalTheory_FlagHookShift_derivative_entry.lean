-- Prove2me | Theorems.hex_24.hex_d0.Thm_GlobalTheory_FlagHookShift_derivative_entry
-- name    : GlobalTheory.FlagHookShift.derivative_entry
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:34:27.010351+00:00
-- url     : https://prove2.me/theorems/24d0baea-5b67-40c1-8911-d958996fafd6
-- title:
--   Flag Hook Shift: derivative entry
-- statement:
--   The Flag Hook Shift construction uses the derivative entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HookTranslationInvariant.lean#L33-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HookTranslationInvariant.lean#L33-L45

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_0d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookTranslationInvariant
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

theorem GlobalTheory.FlagHookShift.derivative_entry {N : ℕ} (m : ℕ) (i : Fin N) :
    Polynomial.derivative (Polynomial.C (C (((m + 1).factorial : ℝ)⁻¹)) *
      (Polynomial.X + Polynomial.C (X i : MvPolynomial (Fin N) ℝ)) ^ (m + 1)) =
    Polynomial.C (C ((m.factorial : ℝ)⁻¹)) * (Polynomial.X + Polynomial.C (X i)) ^ m := by sorry
