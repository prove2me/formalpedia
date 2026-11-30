-- Prove2me | Theorems.hex_01.hex_eb.Thm_GlobalTheory_exp_neg_and_log_pow_div_le_mul
-- name    : GlobalTheory.exp_neg_and_log_pow_div_le_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:33:56.983134+00:00
-- url     : https://prove2.me/theorems/01eb3a39-fd44-5cd9-babd-a9ef84c0272a
-- title:
--   Global Theory: exp neg and log pow div le mul
-- statement:
--   The Global Theory construction uses the exp neg and log pow div le mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExpAndLogPowerLeLinear.lean#L8-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExpAndLogPowerLeLinear.lean#L8-L34

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpAndLogPowerLeLinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.exp_neg_and_log_pow_div_le_mul (d : ℕ) :
    ∃ C : ℝ, ∀ s : ℝ, 0 < s → s ≤ 1 →
      Real.exp (-(s ^ 2)⁻¹ / 3) ≤ C * s ∧ Real.log ((s ^ 2)⁻¹) ^ d / (s ^ 2)⁻¹ ≤ C * s := by sorry
