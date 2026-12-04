-- Prove2me | Theorems.hex_43.hex_c4.Thm_GlobalTheory_OriginBox_abs_auxiliaryVectorUniformizerExponent_le
-- name    : GlobalTheory.OriginBox.abs_auxiliaryVectorUniformizerExponent_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T19:24:20.357364+00:00
-- url     : https://prove2.me/theorems/43c4fd05-e2a8-546d-9d83-2feda1fcb79f
-- title:
--   Origin Box: abs auxiliary Vector Uniformizer Exponent le
-- statement:
--   The Origin Box construction uses the abs auxiliary Vector Uniformizer Exponent le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsOriginBoxValueExponentLe.lean#L28-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsOriginBoxValueExponentLe.lean#L28-L36

import Mathlib
import Definitions.hex_46.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableSetSetOfLe
import Definitions.hex_94.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsOriginBoxValueExponentLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix
noncomputable section
open GlobalTheory GlobalTheory.OriginBox
open GlobalTheory.FunObj GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.RootEx

theorem GlobalTheory.OriginBox.abs_auxiliaryVectorUniformizerExponent_le (a a' : ℤ) {n : Type*} (c M : ℕ) (hc : c ≤ M) (y : n ⊕ Fin c) :
    |auxiliaryVectorUniformizerExponent a a' c y| ≤ (M : ℤ) * (|a| + |a'|) := by sorry
