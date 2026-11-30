-- Prove2me | Theorems.hex_2d.hex_29.Thm_P2M_GroundTheory_Heights__Heights_SliceBoundaryBound_abs_le_of_sq_le_26fe227cf318
-- name    : P2M_GroundTheory_Heights__Heights_SliceBoundaryBound_abs_le_of_sq_le_26fe227cf318
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:37:01.700362+00:00
-- url     : https://prove2.me/theorems/2d29a17f-edb5-5695-b6b0-1a225443d6c0
-- title:
--   P2 M Ground Theory Heights  Heights Slice Boundary Bound abs le of sq le 26fe227cf318: P2 M Ground Theory Heights  Heights Slice Boundary Bound abs le of sq le 26fe227cf318
-- statement:
--   The P2 M Ground Theory Heights  Heights Slice Boundary Bound abs le of sq le 26fe227cf318 construction uses the P2 M Ground Theory Heights  Heights Slice Boundary Bound abs le of sq le 26fe227cf318 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceBoundaryBound.lean#L57-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSliceBoundaryBound.lean#L57-L59

import Mathlib
import Definitions.hex_f6.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceBoundaryBound
import Definitions.hex_76.hex_58.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceFormMass
import Definitions.hex_19.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffBoundaryBound
import Definitions.hex_d9.hex_21.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PMaDensLeibniz
import Definitions.hex_75.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceIdeal
import Definitions.hex_71.hex_aa.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceSectionMass
import Definitions.hex_d8.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PFormIntSymm
import Definitions.hex_9d.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PConeChartGram
import Definitions.hex_24.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetLogNormDens
import Definitions.hex_67.hex_48.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PartsAlg
import Definitions.hex_06.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceBoundaryBound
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
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets ReciprocityTheory.AnForm ReciprocityTheory.AnForm.A
open GroundTheory.Heights₂.Heights.LowerBoundFree.FubiniLevi CutOffBoundaryBound
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.SliceBoundaryBound

theorem P2M_GroundTheory_Heights__Heights_SliceBoundaryBound_abs_le_of_sq_le_26fe227cf318 {v a b : ℝ} (ha : 0 ≤ a) (h : v ^ 2 ≤ a * b) : |v| ≤ 1 * √a * √b := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SliceBoundaryBound».«abs_le_of_sq_le» := P2M_GroundTheory_Heights__Heights_SliceBoundaryBound_abs_le_of_sq_le_26fe227cf318
