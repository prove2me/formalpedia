-- Prove2me | Theorems.hex_13.hex_a4.Thm_GlobalTheory_LineForm_aeval_hs_mul_sub
-- name    : GlobalTheory.LineForm.aeval_hs_mul_sub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:18:38.205246+00:00
-- url     : https://prove2.me/theorems/13a4365b-1b99-516f-9d15-152687c7a5b6
-- title:
--   Line Form: aeval hs mul sub
-- statement:
--   The Line Form construction uses the aeval hs mul sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompleteSymmetricMulDifference.lean#L43-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompleteSymmetricMulDifference.lean#L43-L57

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_af.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompleteSymmetricMulDifference
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open MvPolynomial GlobalTheory.LineForm
open GlobalTheory GlobalTheory.LineForm

theorem GlobalTheory.LineForm.aeval_hs_mul_sub :
    ∀ k : ℕ, aeval ![X 0 + X 1, X 0 * X 1] (hs k) * (X 0 - X 1) =
      (X 0 ^ (k + 1) - X 1 ^ (k + 1) : MvPolynomial (Fin 2) ℝ) := by sorry
