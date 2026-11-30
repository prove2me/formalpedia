-- Prove2me | Theorems.hex_35.hex_6b.Thm_GlobalTheory_ceSum_term_le
-- name    : GlobalTheory.ceSum_term_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-24T22:07:53.305344+00:00
-- url     : https://prove2.me/theorems/356b5369-afc8-4809-8e85-07cf0d981438
-- title:
--   Global Theory: ce Sum term le
-- statement:
--   The Global Theory construction uses the ce Sum term le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CmValuesExponentLogSumLe.lean#L54-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CmValuesExponentLogSumLe.lean#L54-L112

import Mathlib
import Definitions.hex_02.hex_8b.Def_Formalism_PairingDivisors_StatementN
import Definitions.hex_b6.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmValuesExponentLogSumLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open GlobalTheory
open Formalism.PairingDivisionLocalBalance

theorem GlobalTheory.ceSum_term_le (f X l : ℕ) (hX : X ≠ 0) (hp : l.Prime) :
    ((f * padicValNat l 2 + mE l X : ℕ) : ℝ) * Real.log l ≤
      (padicValNat l X : ℝ) * Real.log l + (if l = 2 then ((f : ℝ) + 2) * Real.log 2 else 0)
        + (if l = X + 1 then Real.log ((X : ℝ) + 1) else 0)
        + (if l ≤ X / 2 + 1 then Real.log l else 0) := by sorry
