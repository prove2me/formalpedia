-- Prove2me | solution 1 for GlobalTheory.FlagCurve.coeff_mono_X_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:56:44.465928+00:00
-- url     : https://prove2.me/submissions/17e5497f-fb2a-4f87-b8ad-89df0dab73fa

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_88.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WinSet
import Definitions.hex_13.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffSumPowMulFactorialStatement
import Definitions.hex_3e.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardCrossingSetEqGrassmannianDimStatement
import Definitions.hex_d9.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormLowPolyEqNegSumCrossingStatement
import Definitions.hex_8a.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormLambdaEqTwoSumCrossingStatement
import Definitions.hex_b7.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumCoeffWindowCrossingFiberPointStatement
import Definitions.hex_ff.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockFormCurveClassDegreeSum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagPoly GlobalTheory.FlagForm GlobalTheory.FlagCurve Formalism.DegreeFormula
noncomputable section
open GlobalTheory GlobalTheory.FlagCurve
namespace GlobalTheory.FlagCurve
theorem _root_.solution {σ : Type} [DecidableEq σ] (R : Finset σ) (p : σ) (hp : p ∈ R)
    (ω : MvPolynomial σ ℝ) : coeff (mono R) (X p * ω) = coeff (mono (R.erase p)) ω := by
  have : mono R = mono (R.erase p) + Finsupp.single p 1 := by
    unfold mono; rw [Finset.sum_erase_add _ _ hp]
  rw [this, add_comm, coeff_X_mul]
end GlobalTheory.FlagCurve
