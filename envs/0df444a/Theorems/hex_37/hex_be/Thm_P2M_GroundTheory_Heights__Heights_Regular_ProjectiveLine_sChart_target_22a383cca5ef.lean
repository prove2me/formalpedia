-- Prove2me | Theorems.hex_37.hex_be.Thm_P2M_GroundTheory_Heights__Heights_Regular_ProjectiveLine_sChart_target_22a383cca5ef
-- name    : P2M_GroundTheory_Heights__Heights_Regular_ProjectiveLine_sChart_target_22a383cca5ef
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:25:57.236469+00:00
-- url     : https://prove2.me/theorems/37be8c88-b488-54df-a8f2-b1fd9014766a
-- title:
--   P2 M Ground Theory Heights  Heights Regular Projective Line s Chart target 22a383cca5ef: P2 M Ground Theory Heights  Heights Regular Projective Line s Chart target 22a383cca5ef
-- statement:
--   The P2 M Ground Theory Heights  Heights Regular Projective Line s Chart target 22a383cca5ef construction uses the P2 M Ground Theory Heights  Heights Regular Projective Line s Chart target 22a383cca5ef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Regularisation/ProjectiveLine.lean#L89-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Regularisation/ProjectiveLine.lean#L89-L89

import Mathlib
import Definitions.hex_ef.hex_87.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_Statements
import Definitions.hex_0f.hex_86.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyCharts
import Definitions.hex_80.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_ProjectiveLine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Regular
open MeasureTheory Metric Filter Topology Set
open scoped ContDiff
open GroundTheory.Heights₂.Heights (CP)
open ReciprocityTheory.AnForm.A (IsPsh polyMax Mollifier molli coordDiv limsupExt)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsCompatChart)
open ReciprocityTheory.AnForm (levi)
noncomputable section
open GroundTheory.Heights₂.Heights.Regular.ProjectiveLine

theorem P2M_GroundTheory_Heights__Heights_Regular_ProjectiveLine_sChart_target_22a383cca5ef (i : Fin 2) : (sChart i).target = ball 0 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Regular».«ProjectiveLine».«sChart_target» := P2M_GroundTheory_Heights__Heights_Regular_ProjectiveLine_sChart_target_22a383cca5ef
