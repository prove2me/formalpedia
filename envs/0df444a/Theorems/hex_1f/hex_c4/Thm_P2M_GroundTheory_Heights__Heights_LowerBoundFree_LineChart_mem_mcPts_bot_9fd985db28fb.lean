-- Prove2me | Theorems.hex_1f.hex_c4.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_mem_mcPts_bot_9fd985db28fb
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_mem_mcPts_bot_9fd985db28fb
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:33:25.410332+00:00
-- url     : https://prove2.me/theorems/1fc4ea4e-b9c9-5a68-8bdf-c1098acb6239
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Line Chart mem mc Pts bot 9fd985db28fb: P2 M Ground Theory Heights  Heights Lower Bound Free Line Chart mem mc Pts bot 9fd985db28fb
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Line Chart mem mc Pts bot 9fd985db28fb construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Line Chart mem mc Pts bot 9fd985db28fb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/ProjLineChart.lean#L30-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/ProjLineChart.lean#L30-L41

import Mathlib
import Definitions.hex_30.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsProjLineAmple
import Definitions.hex_9b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterFS
import Definitions.hex_22.hex_3f.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_ProjLineChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open GroundTheory.Heights₂.Heights.LowerBoundFree.LineChart

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_mem_mcPts_bot_9fd985db28fb (z : (Σ k : Unit, PBlk 2 k) → ℂ) :
    z ∈ mcPts (⊥ : Ideal (MRing (PBlk 2))) ↔ ∃ i, z ⟨(), i⟩ ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«LineChart».«mem_mcPts_bot» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_mem_mcPts_bot_9fd985db28fb
