-- Prove2me | Theorems.hex_39.hex_39.Thm_GlobalTheory_LineForm_PolyId_integral_affine
-- name    : GlobalTheory.LineForm.PolyId.integral_affine
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:19:27.956478+00:00
-- url     : https://prove2.me/theorems/3939ca1d-9ea0-5d80-99f5-dfff3f0dab7c
-- title:
--   Poly Id: integral affine
-- statement:
--   The Poly Id construction uses the integral affine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlternatingBinomialSumEqPolynomial.lean#L66-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlternatingBinomialSumEqPolynomial.lean#L66-L74

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_cd.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AevalFibPowExplicit
import Definitions.hex_2a.hex_26.Def_ReciprocityTheory_GeometryOfNumbers_PluriharmonicAnalysis_LogDetSt
import Definitions.hex_8c.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingBinomialSumEqPolynomial
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.LineForm
open GlobalTheory GlobalTheory.LineForm GlobalTheory.LineForm.PolyId

theorem GlobalTheory.LineForm.PolyId.integral_affine (a b : ℝ) (hab : a ≠ b) (n : ℕ) :
    ∫ t in (0:ℝ)..1, (t * a + (1 - t) * b) ^ n = (a ^ (n + 1) - b ^ (n + 1)) / (((n : ℝ) + 1) * (a - b)) := by sorry
