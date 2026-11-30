-- Prove2me | Theorems.hex_44.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_norm_coordScale_apply_le_06a81ea5993f
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_norm_coordScale_apply_le_06a81ea5993f
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:15:48.00531+00:00
-- url     : https://prove2.me/theorems/44c56533-9ff7-512a-8134-b1d5e4c9f168
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit norm coord Scale apply le 06a81ea5993f: P2 M Ground Theory Heights  Heights Analytic Limit norm coord Scale apply le 06a81ea5993f
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit norm coord Scale apply le 06a81ea5993f construction uses the P2 M Ground Theory Heights  Heights Analytic Limit norm coord Scale apply le 06a81ea5993f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PHyperplaneDivisible.lean#L37-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PHyperplaneDivisible.lean#L37-L44

import Mathlib
import Definitions.hex_10.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StRegSectionParts
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_5f.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PHyperplaneDivisible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open Metric Set Filter Topology
open scoped Interval
noncomputable section
variable {D : ℕ}

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_norm_coordScale_apply_le_06a81ea5993f (i : Fin D) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (v : Fin D → ℂ) :
    ‖coordScale i t v‖ ≤ ‖v‖ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«norm_coordScale_apply_le» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_norm_coordScale_apply_le_06a81ea5993f
