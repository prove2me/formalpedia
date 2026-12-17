-- Prove2me | Theorems.hex_1a.hex_96.Thm_ModelDimension_FnCrofton_measurable_matrix_gaussian
-- name    : ModelDimension.FnCrofton.measurable_matrix_gaussian
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:58:43.822953+00:00
-- url     : https://prove2.me/theorems/1a96f330-e817-54ef-a731-c1681dfb2ec1
-- title:
--   Fn Crofton: measurable matrix gaussian
-- statement:
--   The Fn Crofton construction uses the measurable matrix gaussian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/CroftonFormulaFibreSum.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CommonZeroEvaluation/CroftonFormulaFibreSum.lean#L13-L16

import Mathlib
import Definitions.hex_c2.hex_f4.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeIntegralMass
import Definitions.hex_5a.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsSigmaCompactConeInter
import Definitions.hex_a5.hex_86.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CroftonFormulaOpenConeStatement
import Definitions.hex_05.hex_20.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RandomSetSumExpectationStatement
import Definitions.hex_98.hex_27.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MeasurableFibreCountOverStatement
import Definitions.hex_eb.hex_12.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_CroftonFormulaFibreSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory.Heights₂.Heights MeasureTheory MvPolynomial Matrix GlobalTheory.CompanionTheory.Ar.Short.Crofton
open scoped ENNReal
open ModelDimension ModelDimension.FnCrofton

theorem ModelDimension.FnCrofton.measurable_matrix_gaussian (m n : ℕ) :
    Measurable (matGauss : (Fin m → Fin n → ℂ) → ℝ≥0∞) := by sorry
