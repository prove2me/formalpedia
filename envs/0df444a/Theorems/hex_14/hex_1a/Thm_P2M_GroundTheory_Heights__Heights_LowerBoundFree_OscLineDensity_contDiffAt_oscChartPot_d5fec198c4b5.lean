-- Prove2me | Theorems.hex_14.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_OscLineDensity_contDiffAt_oscChartPot_d5fec198c4b5
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_OscLineDensity_contDiffAt_oscChartPot_d5fec198c4b5
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:54:18.85316+00:00
-- url     : https://prove2.me/theorems/141ae759-c216-5d46-b519-bc23d9f46aee
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Osc Line Density cont Diff At osc Chart Pot d5fec198c4b5: P2 M Ground Theory Heights  Heights Lower Bound Free Osc Line Density cont Diff At osc Ch
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Osc Line Density cont Diff At osc Chart Pot d5fec198c4b5 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Osc Line Density cont Diff At osc Chart Pot d5fec198c4b5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/POscLineDensity.lean#L39-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/POscLineDensity.lean#L39-L54

import Mathlib
import Definitions.hex_90.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StatementsOscLineDensity
import Definitions.hex_66.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StatementsLaplacianHoloComp
import Definitions.hex_9b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterFS
import Definitions.hex_a8.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_POscLineDensity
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
open InnerProductSpace Laplacian ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open GroundTheory.Heights₂.Heights.LowerBoundFree.OscLineDensity

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_OscLineDensity_contDiffAt_oscChartPot_d5fec198c4b5 {x : ℂ} (hx : x ≠ 0) : ContDiffAt ℝ 2 OscLine.oscChartPot x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«OscLineDensity».«contDiffAt_oscChartPot» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_OscLineDensity_contDiffAt_oscChartPot_d5fec198c4b5
