-- Prove2me | Theorems.hex_3c.hex_f7.Thm_GlobalTheory_ThFr_differentiable_polyDeriv
-- name    : GlobalTheory.ThFr.differentiable_polyDeriv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:10:14.496054+00:00
-- url     : https://prove2.me/theorems/3cf7cc7f-a97d-5b1b-9933-568cf25e4f27
-- title:
--   Th Fr: differentiable poly Deriv
-- statement:
--   The Th Fr construction uses the differentiable poly Deriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/DifferentiablePolyDeriv.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/DifferentiablePolyDeriv.lean#L17-L20

import Mathlib
import Definitions.hex_1c.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ColTorusA
import Definitions.hex_bf.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_L2NormFundamentalDomain
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Definitions.hex_48.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_PolyDerivSmulLetter
import Definitions.hex_3c.hex_71.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CardToMultisetEqDegree
import Definitions.hex_7d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_DifferentiablePolyDeriv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.I2
open GlobalTheory GlobalTheory.ThFr
variable {σ W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] {F : W → ℂ}

theorem GlobalTheory.ThFr.differentiable_polyDeriv (hF : ContDiff ℂ (⊤ : ℕ∞) F) (P : MvPolynomial σ ℂ) (u : σ → W) :
    Differentiable ℂ fun y => polyDeriv P u F y := by sorry
