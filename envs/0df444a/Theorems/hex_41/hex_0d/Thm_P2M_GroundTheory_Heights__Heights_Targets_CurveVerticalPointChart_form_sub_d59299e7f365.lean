-- Prove2me | Theorems.hex_41.hex_0d.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointChart_form_sub_d59299e7f365
-- name    : P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointChart_form_sub_d59299e7f365
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:36:16.724185+00:00
-- url     : https://prove2.me/theorems/410d75ab-0324-58e0-890f-9fd67f7bd167
-- title:
--   P2 M Ground Theory Heights  Heights Targets Curve Vertical Point Chart form sub d59299e7f365: P2 M Ground Theory Heights  Heights Targets Curve Vertical Point Chart form sub d59299e7f365
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Curve Vertical Point Chart form sub d59299e7f365 construction uses the P2 M Ground Theory Heights  Heights Targets Curve Vertical Point Chart form sub d59299e7f365 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/CurveVerticalPointChart.lean#L33-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/CurveVerticalPointChart.lean#L33-L39

import Mathlib
import Definitions.hex_8b.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveVertPointLengthSteps
import Definitions.hex_47.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_CurveCountObjects
import Definitions.hex_24.hex_b0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSmallSectionsNonzero
import Definitions.hex_f6.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AvoidRing
import Definitions.hex_43.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_CurveVerticalPointChart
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.Targets.CurveVerticalPointChart
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointChart_form_sub_d59299e7f365 {f g : MRing ι} {a : K → ℕ} (hf : IsMultiHomog f a) (hg : IsMultiHomog g a) :
    IsMultiHomog (f - g) a := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«CurveVerticalPointChart».«form_sub» := P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointChart_form_sub_d59299e7f365
