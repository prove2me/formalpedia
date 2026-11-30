-- Prove2me | Theorems.hex_0a.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_Regular_ProjectiveLine_cpEta_smooth_0e55312203dc
-- name    : P2M_GroundTheory_Heights__Heights_Regular_ProjectiveLine_cpEta_smooth_0e55312203dc
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:34:33.502649+00:00
-- url     : https://prove2.me/theorems/0ab03970-a0c8-5e15-b71b-0718625655f8
-- title:
--   P2 M Ground Theory Heights  Heights Regular Projective Line cp Eta smooth 0e55312203dc: P2 M Ground Theory Heights  Heights Regular Projective Line cp Eta smooth 0e55312203dc
-- statement:
--   The P2 M Ground Theory Heights  Heights Regular Projective Line cp Eta smooth 0e55312203dc construction uses the P2 M Ground Theory Heights  Heights Regular Projective Line cp Eta smooth 0e55312203dc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Regularisation/ProjectiveLine.lean#L483-L488
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Regularisation/ProjectiveLine.lean#L483-L488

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

theorem P2M_GroundTheory_Heights__Heights_Regular_ProjectiveLine_cpEta_smooth_0e55312203dc (j : Fin 2) : cpAtlas.SmoothOn (cpMid j) (cpEta j) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Regular».«ProjectiveLine».«cpEta_smooth» := P2M_GroundTheory_Heights__Heights_Regular_ProjectiveLine_cpEta_smooth_0e55312203dc
