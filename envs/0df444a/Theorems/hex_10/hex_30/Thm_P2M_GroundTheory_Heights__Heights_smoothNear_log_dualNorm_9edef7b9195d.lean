-- Prove2me | Theorems.hex_10.hex_30.Thm_P2M_GroundTheory_Heights__Heights_smoothNear_log_dualNorm_9edef7b9195d
-- name    : P2M_GroundTheory_Heights__Heights_smoothNear_log_dualNorm_9edef7b9195d
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:37:09.476045+00:00
-- url     : https://prove2.me/theorems/1030e712-144c-59d0-9ae7-c4754bea75f0
-- title:
--   P2 M Ground Theory Heights  Heights smooth Near log dual Norm 9edef7b9195d: P2 M Ground Theory Heights  Heights smooth Near log dual Norm 9edef7b9195d
-- statement:
--   The P2 M Ground Theory Heights  Heights smooth Near log dual Norm 9edef7b9195d construction uses the P2 M Ground Theory Heights  Heights smooth Near log dual Norm 9edef7b9195d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PPlaneSliceMass.lean#L196-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PPlaneSliceMass.lean#L196-L211

import Mathlib
import Definitions.hex_e6.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StPlaneSliceMass
import Definitions.hex_af.hex_11.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_PFubiniStudyChartDensity
import Definitions.hex_da.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_AMassStA
import Definitions.hex_67.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PPlaneSliceMass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology ComplexSets
open scoped ContDiff Matrix
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_smoothNear_log_dualNorm_9edef7b9195d (e : ℕ) :
    SmoothNear (zeroSet (affChartIdeal e)) fun x => Real.log ((HermNorm.std (e + 1)).dualNorm x) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«smoothNear_log_dualNorm» := P2M_GroundTheory_Heights__Heights_smoothNear_log_dualNorm_9edef7b9195d
