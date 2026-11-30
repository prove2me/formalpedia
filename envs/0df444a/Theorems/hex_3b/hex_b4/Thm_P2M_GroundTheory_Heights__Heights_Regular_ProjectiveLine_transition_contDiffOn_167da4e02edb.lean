-- Prove2me | Theorems.hex_3b.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_Regular_ProjectiveLine_transition_contDiffOn_167da4e02edb
-- name    : P2M_GroundTheory_Heights__Heights_Regular_ProjectiveLine_transition_contDiffOn_167da4e02edb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:18:40.590069+00:00
-- url     : https://prove2.me/theorems/3bb4d5d3-1428-55b7-b0de-7a9918b7668d
-- title:
--   P2 M Ground Theory Heights  Heights Regular Projective Line transition cont Diff On 167da4e02edb: P2 M Ground Theory Heights  Heights Regular Projective Line transition cont Diff On 167da4e02edb
-- statement:
--   The P2 M Ground Theory Heights  Heights Regular Projective Line transition cont Diff On 167da4e02edb construction uses the P2 M Ground Theory Heights  Heights Regular Projective Line transition cont Diff On 167da4e02edb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Regularisation/ProjectiveLine.lean#L422-L425
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Regularisation/ProjectiveLine.lean#L422-L425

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

theorem P2M_GroundTheory_Heights__Heights_Regular_ProjectiveLine_transition_contDiffOn_167da4e02edb (k j : Fin 2) :
    ContDiffOn ℝ ∞ (fun z => (2 : ℂ)⁻¹ • CP.chartCoord j (CP.chartInv k z))
      {z | CP.chartVec k z j ≠ 0} := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Regular».«ProjectiveLine».«transition_contDiffOn» := P2M_GroundTheory_Heights__Heights_Regular_ProjectiveLine_transition_contDiffOn_167da4e02edb
