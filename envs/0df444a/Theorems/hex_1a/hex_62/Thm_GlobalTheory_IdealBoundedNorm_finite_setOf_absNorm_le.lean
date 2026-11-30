-- Prove2me | Theorems.hex_1a.hex_62.Thm_GlobalTheory_IdealBoundedNorm_finite_setOf_absNorm_le
-- name    : GlobalTheory.IdealBoundedNorm.finite_setOf_absNorm_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:43:47.92712+00:00
-- url     : https://prove2.me/theorems/1a62039c-bed6-48d4-a8cb-f577ad54a35c
-- title:
--   Ideal Bounded Norm: finite set Of abs Norm le
-- statement:
--   The Ideal Bounded Norm construction uses the finite set Of abs Norm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NcardAbsNormLePowPred.lean#L8-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NcardAbsNormLePowPred.lean#L8-L14

import Mathlib
import Definitions.hex_8c.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIdealInClassOfNormLeSqrtDiscr
import Definitions.hex_62.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NcardAbsNormLePowPred
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Finset
open GlobalTheory GlobalTheory.IdealBoundedNorm

theorem GlobalTheory.IdealBoundedNorm.finite_setOf_absNorm_le (K : Type) [Field K] [NumberField K] (Y : ℝ) :
    {I : Ideal (𝓞 K) | I ≠ ⊥ ∧ (Ideal.absNorm I : ℝ) ≤ Y}.Finite := by sorry
