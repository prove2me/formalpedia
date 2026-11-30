-- Prove2me | Theorems.hex_06.hex_b0.Thm_GlobalTheory_UnipotentLog_isNilpotent_lg
-- name    : GlobalTheory.UnipotentLog.isNilpotent_lg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:50:33.935953+00:00
-- url     : https://prove2.me/theorems/06b0f1da-0ed1-49b1-9bf3-6a3ccf1eb8df
-- title:
--   Unipotent Log: is Nilpotent lg
-- statement:
--   The Unipotent Log construction uses the is Nilpotent lg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentPolynomialInLog.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentPolynomialInLog.lean#L17-L21

import Mathlib
import Definitions.hex_22.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilpotentExpInjectiveCommutingStatement
import Definitions.hex_bc.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilpotentExpLogSeriesStatement
import Definitions.hex_ce.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilpotentMatrixPowDimEqZeroStatement
import Definitions.hex_d0.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentPolynomialInLog
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.UnipotentLog

theorem GlobalTheory.UnipotentLog.isNilpotent_lg {d : ℕ} {X : Matrix (Fin d) (Fin d) ℂ} (h : IsNilpotent X) :
    IsNilpotent (lg d X) := by sorry
