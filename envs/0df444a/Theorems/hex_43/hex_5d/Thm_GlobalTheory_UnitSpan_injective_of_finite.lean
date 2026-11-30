-- Prove2me | Theorems.hex_43.hex_5d.Thm_GlobalTheory_UnitSpan_injective_of_finite
-- name    : GlobalTheory.UnitSpan.injective_of_finite
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:50:44.690825+00:00
-- url     : https://prove2.me/theorems/435da243-6ddd-4abf-986e-3f4f1da378cf
-- title:
--   Unit Span: injective of finite
-- statement:
--   The Unit Span construction uses the injective of finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitLogarithmSpanning.lean#L8-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitLogarithmSpanning.lean#L8-L21

import Mathlib
import Definitions.hex_bf.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitLogSpanTraceZeroStatement
import Definitions.hex_c7.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitPowerInOrderStatement
import Definitions.hex_16.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitLogarithmSpanning
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.UnitSpan

theorem GlobalTheory.UnitSpan.injective_of_finite (K : Type) [CommRing K] [IsDomain K] [Module.Finite ℤ K]
    (τ : K →+* ℂ) : Function.Injective τ := by sorry
