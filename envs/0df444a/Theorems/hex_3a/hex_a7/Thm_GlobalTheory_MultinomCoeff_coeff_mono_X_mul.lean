-- Prove2me | Theorems.hex_3a.hex_a7.Thm_GlobalTheory_MultinomCoeff_coeff_mono_X_mul
-- name    : GlobalTheory.MultinomCoeff.coeff_mono_X_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T13:07:51.685135+00:00
-- url     : https://prove2.me/theorems/3aa7173d-9a5d-533c-bffc-e105aaf41209
-- title:
--   Multinom Coeff: coeff mono X mul
-- statement:
--   The Multinom Coeff construction uses the coeff mono X mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffSumPowMulFactorial.lean#L26-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffSumPowMulFactorial.lean#L26-L31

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

theorem GlobalTheory.MultinomCoeff.coeff_mono_X_mul {σ : Type} [DecidableEq σ] (T : Finset σ) (s : σ) (ω : MvPolynomial σ ℝ) :
    coeff (mono T) (X s * ω) = if s ∈ T then coeff (mono (T.erase s)) ω else 0 := by sorry
