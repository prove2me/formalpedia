-- Prove2me | Theorems.hex_34.hex_ae.Thm_P2M_ChowFormHeightComparison__CF_C_hausdorffMeasure_zero_4ebfeb1c009a
-- name    : P2M_ChowFormHeightComparison__CF_C_hausdorffMeasure_zero_4ebfeb1c009a
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T13:20:56.819473+00:00
-- url     : https://prove2.me/theorems/34aee4b7-2931-583c-984c-9e64a58fd7c7
-- title:
--   P2 M Chow Form Height Comparison  CF C hausdorff Measure zero 4ebfeb1c009a: P2 M Chow Form Height Comparison  CF C hausdorff Measure zero 4ebfeb1c009a
-- statement:
--   The P2 M Chow Form Height Comparison  CF C hausdorff Measure zero 4ebfeb1c009a construction uses the P2 M Chow Form Height Comparison  CF C hausdorff Measure zero 4ebfeb1c009a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/MemMinimalPrimesOfMemSupport.lean#L45-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/MemMinimalPrimesOfMemSupport.lean#L45-L51

import Definitions.hex_c8.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_Assembly
import Definitions.hex_34.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeMeetNull
import Definitions.hex_f6.hex_4c.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_MemMinimalPrimesOfMemSupport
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
open MvPolynomial MeasureTheory GroundTheory.Heights₂.Heights
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF ChowFormHeightComparison₂.CF.C
variable {n : ℕ}

theorem P2M_ChowFormHeightComparison__CF_C_hausdorffMeasure_zero_4ebfeb1c009a (e : ℕ) :
    Measure.hausdorffMeasure ((2 * (e + 1) : ℕ) : ℝ) ({0} : Set (EuclideanSpace ℂ (Fin n))) = 0 := by sorry

alias «ChowFormHeightComparison₂».«CF».«C».«hausdorffMeasure_zero» := P2M_ChowFormHeightComparison__CF_C_hausdorffMeasure_zero_4ebfeb1c009a
