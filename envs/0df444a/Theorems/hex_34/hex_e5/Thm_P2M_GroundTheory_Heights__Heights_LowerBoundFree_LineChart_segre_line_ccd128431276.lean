-- Prove2me | Theorems.hex_34.hex_e5.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_segre_line_ccd128431276
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_segre_line_ccd128431276
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:41:52.113181+00:00
-- url     : https://prove2.me/theorems/34e55b36-50e3-54b8-ab38-8e01c668d2ca
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Line Chart segre line ccd128431276: P2 M Ground Theory Heights  Heights Lower Bound Free Line Chart segre line ccd128431276
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Line Chart segre line ccd128431276 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Line Chart segre line ccd128431276 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/ProjLineChart.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/ProjLineChart.lean#L16-L18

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_segre_line_ccd128431276 (z : (Σ k : Unit, PBlk 2 k) → ℂ) (i : (k : Unit) → PBlk 2 k) :
    segre z i = z ⟨(), i ()⟩ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«LineChart».«segre_line» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_segre_line_ccd128431276
