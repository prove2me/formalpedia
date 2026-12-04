-- Prove2me | Theorems.hex_1d.hex_fb.Thm_GlobalTheory_QLog_SqZero_mvPolynomialEval_truncFinsupp_eq_sum_coeff_mul_prod
-- name    : GlobalTheory.QLog.SqZero.mvPolynomialEval_truncFinsupp_eq_sum_coeff_mul_prod
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T06:56:31.42925+00:00
-- url     : https://prove2.me/theorems/1dfb6072-c014-558f-afa6-49d5fd7faf1d
-- title:
--   Sq Zero: mv Polynomial Eval trunc Finsupp eq sum coeff mul prod
-- statement:
--   The Sq Zero construction uses the mv Polynomial Eval trunc Finsupp eq sum coeff mul prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasValLogOfMulSelfEqZero.lean#L18-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasValLogOfMulSelfEqZero.lean#L18-L31

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_38.hex_01.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FormalExpMulFormalExpNeg
import Definitions.hex_6f.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueHasPAdicPowerSeriesValueOfDiffCoeffsStatement
import Definitions.hex_ce.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasPAdicPowerSeriesValueAddSmulMapStatement
import Definitions.hex_66.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasPAdicPowerSeriesValueMapOfContinuousEvaluatioStatement
import Definitions.hex_f9.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicEvaluationSubstCompatibleThickeningStatement
import Definitions.hex_43.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasPAdicPowerSeriesValueSubMemPdIdealStatement
import Definitions.hex_70.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicContinuousEvaluationExistsUniqueSubstNaturaStatement
import Definitions.hex_07.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasValLogOfMulSelfEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat GlobalTheory.FormalCalc
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.QLog GlobalTheory.QLog.SqZero

theorem GlobalTheory.QLog.SqZero.mvPolynomialEval_truncFinsupp_eq_sum_coeff_mul_prod {R σ : Type} [CommRing R] [Fintype σ] [DecidableEq σ] (w : σ → R)
    (n : σ →₀ ℕ) (f : MvPowerSeries σ R) :
    MvPolynomial.eval w (trunc' R n f) = ∑ β ∈ Finset.Iic n, coeff β f * ∏ i ∈ β.support, w i ^ β i := by sorry
