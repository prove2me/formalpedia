-- Prove2me | Theorems.hex_20.hex_01.Thm_GlobalTheory_FlagHookShift_derivative_shiftR
-- name    : GlobalTheory.FlagHookShift.derivative_shiftR
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:35:08.192175+00:00
-- url     : https://prove2.me/theorems/20017c3b-c40d-4772-ace0-5cae88a10685
-- title:
--   Flag Hook Shift: derivative shift R
-- statement:
--   The Flag Hook Shift construction uses the derivative shift R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HookTranslationInvariant.lean#L164-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HookTranslationInvariant.lean#L164-L177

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

theorem GlobalTheory.FlagHookShift.derivative_shiftR {N k : ℕ} (h2 : 2 ≤ k) (hk : k ≤ N) :
    Polynomial.derivative (∑ r ∈ range k, (-1) ^ r * shiftE (hookRho N k r)) = 0 := by sorry
