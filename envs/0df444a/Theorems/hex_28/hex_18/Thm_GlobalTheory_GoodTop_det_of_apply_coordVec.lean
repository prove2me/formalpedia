-- Prove2me | Theorems.hex_28.hex_18.Thm_GlobalTheory_GoodTop_det_of_apply_coordVec
-- name    : GlobalTheory.GoodTop.det_of_apply_coordVec
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T23:47:58.3526+00:00
-- url     : https://prove2.me/theorems/28187aca-a269-540a-b618-a4e6becb7a7f
-- title:
--   Good Top: det of apply coord Vec
-- statement:
--   The Good Top construction uses the det of apply coord Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolarisedTopChernCoeffCurvatureCompHolomorphic.lean#L42-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolarisedTopChernCoeffCurvatureCompHolomorphic.lean#L42-L45

import Mathlib
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
import Definitions.hex_db.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisedTopChernCoeffLinearSubstitutionStatement
import Definitions.hex_1f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisedTopChernCoeffCurvatureCompHolomorphic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.GoodTop
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff Matrix ComplexConjugate
open GlobalTheory GlobalTheory.GoodTop

theorem GlobalTheory.GoodTop.det_of_apply_coordVec {n : ℕ} (L : V n →L[ℂ] V n) :
    (Matrix.of fun c a => L (coordVec a) c).det = L.det := by sorry
