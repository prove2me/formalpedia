-- Prove2me | Theorems.hex_0d.hex_1f.Thm_GlobalTheory_FinGL_numBlockSetsOfTotalSize_le_choose
-- name    : GlobalTheory.FinGL.numBlockSetsOfTotalSize_le_choose
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:14:30.614206+00:00
-- url     : https://prove2.me/theorems/0d1f6a57-4a8d-54de-bd1a-d67b7638aeb4
-- title:
--   Fin GL: num Block Sets Of Total Size le choose
-- statement:
--   The Fin GL construction uses the num Block Sets Of Total Size le choose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumNumBlockSetsMulGammaTwoSidedBounds.lean#L25-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumNumBlockSetsMulGammaTwoSidedBounds.lean#L25-L46

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_19.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumNumBlockSetsMulGammaTwoSidedBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.FinGL Formalism.L2.DIV Module
open GlobalTheory GlobalTheory.FinGL

theorem GlobalTheory.FinGL.numBlockSetsOfTotalSize_le_choose {r : ℕ} (b : Fin r → ℕ) (j : ℕ) : splitDoublingNBlock b j ≤ r.choose j := by sorry
