-- Prove2me | Theorems.hex_31.hex_ff.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_OscLineDensity_oscChartPot_eq_3718cb62f3b0
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_OscLineDensity_oscChartPot_eq_3718cb62f3b0
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:54:18.191217+00:00
-- url     : https://prove2.me/theorems/31fffbf2-9b12-5f2c-94a0-0650a73386ae
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Osc Line Density osc Chart Pot eq 3718cb62f3b0: P2 M Ground Theory Heights  Heights Lower Bound Free Osc Line Density osc Chart Pot eq 3718cb62f3b0
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Osc Line Density osc Chart Pot eq 3718cb62f3b0 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Osc Line Density osc Chart Pot eq 3718cb62f3b0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/POscLineDensity.lean#L34-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/POscLineDensity.lean#L34-L37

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_OscLineDensity_oscChartPot_eq_3718cb62f3b0 (x : ℂ) : OscLine.oscChartPot x =
    Real.log (Real.sqrt (Real.exp (2 * Taut.oscW x)) /
      Real.sqrt (1 + Real.exp (2 * Taut.oscW x) * ‖x‖ ^ 2)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«OscLineDensity».«oscChartPot_eq» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_OscLineDensity_oscChartPot_eq_3718cb62f3b0
