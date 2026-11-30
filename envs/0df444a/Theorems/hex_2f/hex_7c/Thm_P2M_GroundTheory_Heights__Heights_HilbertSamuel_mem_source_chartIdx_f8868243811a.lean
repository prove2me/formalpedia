-- Prove2me | Theorems.hex_2f.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_mem_source_chartIdx_f8868243811a
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_mem_source_chartIdx_f8868243811a
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:28:27.874121+00:00
-- url     : https://prove2.me/theorems/2f7c2324-07fd-4f89-a6af-7153212c27e1
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel mem source chart Idx f8868243811a: P2 M Ground Theory Heights  Heights Hilbert Samuel mem source chart Idx f8868243811a
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel mem source chart Idx f8868243811a construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel mem source chart Idx f8868243811a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLocalBergmanBound.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLocalBergmanBound.lean#L16-L17

import Mathlib
import Definitions.hex_29.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBergman
import Definitions.hex_4b.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartBergman
import Definitions.hex_77.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_BergmanNorms
import Definitions.hex_72.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLocalBergmanBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open scoped ContDiff
noncomputable section
variable {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X} {L : HolLineBundle A}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_mem_source_chartIdx_f8868243811a (A : FinHolAtlas D X) (x : X) : x ∈ (A.chart (chartIdx A x)).source := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«mem_source_chartIdx» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_mem_source_chartIdx_f8868243811a
