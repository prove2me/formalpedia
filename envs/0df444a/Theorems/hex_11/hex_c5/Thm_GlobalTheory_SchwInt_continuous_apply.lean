-- Prove2me | Theorems.hex_11.hex_c5.Thm_GlobalTheory_SchwInt_continuous_apply
-- name    : GlobalTheory.SchwInt.continuous_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:08:27.137788+00:00
-- url     : https://prove2.me/theorems/11c56439-4d24-494b-9e5d-ada6cfddef52
-- title:
--   Schw Int: continuous apply
-- statement:
--   The Schw Int construction uses the continuous apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousIteratedFDerivApply.lean#L40-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousIteratedFDerivApply.lean#L40-L44

import Mathlib
import Definitions.hex_61.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousIteratedFDerivApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.SchwInt

theorem GlobalTheory.SchwInt.continuous_apply {V P : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace P] {G : P → SchwartzMap V ℂ} (hG : Continuous G) (x : V) :
    Continuous fun p => G p x := by sorry
