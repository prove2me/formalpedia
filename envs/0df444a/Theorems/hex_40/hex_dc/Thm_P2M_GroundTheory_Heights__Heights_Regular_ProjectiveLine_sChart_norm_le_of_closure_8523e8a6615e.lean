-- Prove2me | Theorems.hex_40.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Regular_ProjectiveLine_sChart_norm_le_of_closure_8523e8a6615e
-- name    : P2M_GroundTheory_Heights__Heights_Regular_ProjectiveLine_sChart_norm_le_of_closure_8523e8a6615e
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:34:39.183281+00:00
-- url     : https://prove2.me/theorems/40dc48ad-6058-54d8-a7bf-ef99abce43ae
-- title:
--   P2 M Ground Theory Heights  Heights Regular Projective Line s Chart norm le of closure 8523e8a6615e: P2 M Ground Theory Heights  Heights Regular Projective Line s Chart norm le of closure 8523e8a6615e
-- statement:
--   The P2 M Ground Theory Heights  Heights Regular Projective Line s Chart norm le of closure 8523e8a6615e construction uses the P2 M Ground Theory Heights  Heights Regular Projective Line s Chart norm le of closure 8523e8a6615e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Regularisation/ProjectiveLine.lean#L475-L481
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Regularisation/ProjectiveLine.lean#L475-L481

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

theorem P2M_GroundTheory_Heights__Heights_Regular_ProjectiveLine_sChart_norm_le_of_closure_8523e8a6615e (j : Fin 2) (x : CP 1) (hx : x ∈ closure (cpMid j)) :
    x ∈ CP.chartDomain j ∧ ‖sChart j x‖ ≤ 7 / 8 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Regular».«ProjectiveLine».«sChart_norm_le_of_closure» := P2M_GroundTheory_Heights__Heights_Regular_ProjectiveLine_sChart_norm_le_of_closure_8523e8a6615e
