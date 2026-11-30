-- Prove2me | Theorems.hex_15.hex_15.Thm_GlobalTheory_MultinomCoeff_mem_support_mono
-- name    : GlobalTheory.MultinomCoeff.mem_support_mono
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T13:07:54.025337+00:00
-- url     : https://prove2.me/theorems/1515c8d4-cb02-5df5-ab70-50f3ab50bb10
-- title:
--   Multinom Coeff: mem support mono
-- statement:
--   The Multinom Coeff construction uses the mem support mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffSumPowMulFactorial.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffSumPowMulFactorial.lean#L22-L24

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_88.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WinSet
import Definitions.hex_69.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffSumPowMulFactorial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagPoly GlobalTheory.FlagForm GlobalTheory.FlagCurve Formalism.DegreeFormula
open GlobalTheory GlobalTheory.MultinomCoeff

theorem GlobalTheory.MultinomCoeff.mem_support_mono {σ : Type} [DecidableEq σ] (T : Finset σ) (s : σ) :
    s ∈ (mono T).support ↔ s ∈ T := by sorry
