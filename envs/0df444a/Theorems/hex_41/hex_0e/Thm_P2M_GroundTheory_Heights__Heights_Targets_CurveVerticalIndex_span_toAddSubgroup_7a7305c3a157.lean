-- Prove2me | Theorems.hex_41.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalIndex_span_toAddSubgroup_7a7305c3a157
-- name    : P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalIndex_span_toAddSubgroup_7a7305c3a157
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:38:04.66675+00:00
-- url     : https://prove2.me/theorems/410ec258-4ae5-5cf4-8c77-d7cb6a02891b
-- title:
--   P2 M Ground Theory Heights  Heights Targets Curve Vertical Index span to Add Subgroup 7a7305c3a157: P2 M Ground Theory Heights  Heights Targets Curve Vertical Index span to Add Subgroup 7a7305c3a157
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Curve Vertical Index span to Add Subgroup 7a7305c3a157 construction uses the P2 M Ground Theory Heights  Heights Targets Curve Vertical Index span to Add Subgroup 7a7305c3a157 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PCurveVertIndex.lean#L20-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PCurveVertIndex.lean#L20-L29

import Mathlib
import Definitions.hex_6e.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveVertIndexSteps
import Definitions.hex_3a.hex_5d.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PLogCardLength
import Definitions.hex_33.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_PCurveDivVertical
import Definitions.hex_e4.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLiftBirationalAmple
import Definitions.hex_42.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PCurveVertIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2
noncomputable section
open GroundTheory.Heights₂.Heights.Targets.CurveVerticalIndex
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
omit [Fintype K] [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalIndex_span_toAddSubgroup_7a7305c3a157 (y : (Σ k, ι k) → Ω) (x : Ω) :
    (Submodule.span (curveRing y) {x}).toAddSubgroup = curveMul y x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«CurveVerticalIndex».«span_toAddSubgroup» := P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalIndex_span_toAddSubgroup_7a7305c3a157
