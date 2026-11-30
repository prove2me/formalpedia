-- Prove2me | Theorems.hex_04.hex_a5.Thm_GlobalTheory_PrimeRecipSum_sum_inv_pred_le
-- name    : GlobalTheory.PrimeRecipSum.sum_inv_pred_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:52:32.174727+00:00
-- url     : https://prove2.me/theorems/04a54e2a-3bba-4ccd-96b2-13679a9391c7
-- title:
--   Prime Recip Sum: sum inv pred le
-- statement:
--   The Prime Recip Sum construction uses the sum inv pred le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumPrimesInvPredLeLoglog.lean#L41-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumPrimesInvPredLeLoglog.lean#L41-L119

import Mathlib
import Definitions.hex_93.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SumPrimeLogDivPredLeLogAdd
import Definitions.hex_fb.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumPrimesInvPredLeLoglog
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PrimeRecipSum
open Finset

theorem GlobalTheory.PrimeRecipSum.sum_inv_pred_le : ∀ y : ℕ, 3 ≤ y →
    ∑ p ∈ (Finset.range (y + 1)).filter Nat.Prime, 1 / ((p : ℝ) - 1)
      ≤ 7 * Real.log (Real.log y) + 6 := by sorry
