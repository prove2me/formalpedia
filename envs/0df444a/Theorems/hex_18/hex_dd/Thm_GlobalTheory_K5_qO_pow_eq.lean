-- Prove2me | Theorems.hex_18.hex_dd.Thm_GlobalTheory_K5_qO_pow_eq
-- name    : GlobalTheory.K5.qO_pow_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:35:45.987397+00:00
-- url     : https://prove2.me/theorems/18dd6deb-d122-543b-bb9f-a3cc8b6dfbb6
-- title:
--   K5: q O pow eq
-- statement:
--   The K5 construction uses the q O pow eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PAdicCompletionLaurentEqSumPthPowersModP.lean#L10-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PAdicCompletionLaurentEqSumPthPowersModP.lean#L10-L13

import Mathlib
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_76.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LaurentSeriesPadicExistsPthPowerCombinationStatement
import Definitions.hex_fe.hex_07.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PAdicCompletionLaurentEqSumPthPowersModP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt GlobalTheory.K5
open scoped NNReal
open GlobalTheory GlobalTheory.K5

theorem GlobalTheory.K5.qO_pow_eq (p : ℕ) [Fact p.Prime] (j : ℕ) :
    qO p ^ j = algebraMap (Lau p) (O0 p) (HahnSeries.single (j : ℤ) (1 : ℤ_[p])) := by sorry
