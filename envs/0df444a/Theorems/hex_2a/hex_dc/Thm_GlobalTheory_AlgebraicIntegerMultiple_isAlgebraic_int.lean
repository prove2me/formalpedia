-- Prove2me | Theorems.hex_2a.hex_dc.Thm_GlobalTheory_AlgebraicIntegerMultiple_isAlgebraic_int
-- name    : GlobalTheory.AlgebraicIntegerMultiple.isAlgebraic_int
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:59:00.711408+00:00
-- url     : https://prove2.me/theorems/2adc877d-da2c-5a0c-8736-157d2e7a8953
-- title:
--   Algebraic Integer Multiple: is Algebraic int
-- statement:
--   The Algebraic Integer Multiple construction uses the is Algebraic int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAlgebraicInt.lean#L7-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAlgebraicInt.lean#L7-L9

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAlgebraicInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.AlgebraicIntegerMultiple
open NumberField

theorem GlobalTheory.AlgebraicIntegerMultiple.isAlgebraic_int {E : Type} [Field E] [NumberField E] (c : E) : IsAlgebraic ℤ c := by sorry
