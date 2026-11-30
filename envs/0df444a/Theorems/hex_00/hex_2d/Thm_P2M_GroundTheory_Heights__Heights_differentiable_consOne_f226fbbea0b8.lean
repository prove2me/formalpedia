-- Prove2me | Theorems.hex_00.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_differentiable_consOne_f226fbbea0b8
-- name    : P2M_GroundTheory_Heights__Heights_differentiable_consOne_f226fbbea0b8
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:37:18.311523+00:00
-- url     : https://prove2.me/theorems/002d1d45-43db-5b6b-b0c3-9e2957e32f89
-- title:
--   P2 M Ground Theory Heights  Heights differentiable cons One f226fbbea0b8: P2 M Ground Theory Heights  Heights differentiable cons One f226fbbea0b8
-- statement:
--   The P2 M Ground Theory Heights  Heights differentiable cons One f226fbbea0b8 construction uses the P2 M Ground Theory Heights  Heights differentiable cons One f226fbbea0b8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PPlaneSliceMass.lean#L82-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PPlaneSliceMass.lean#L82-L89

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

theorem P2M_GroundTheory_Heights__Heights_differentiable_consOne_f226fbbea0b8 (e : ℕ) :
    Differentiable ℂ (fun y : Fin e → ℂ => (Fin.cons 1 y : Fin (e + 1) → ℂ)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«differentiable_consOne» := P2M_GroundTheory_Heights__Heights_differentiable_consOne_f226fbbea0b8
