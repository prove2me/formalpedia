-- Prove2me | Theorems.hex_03.hex_69.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_lineDataScaled_j__2b44f2337fa8
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_lineDataScaled_j__2b44f2337fa8
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:25:06.574571+00:00
-- url     : https://prove2.me/theorems/03693e63-9677-4ae7-9018-116c8362eed2
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Line line Data Scaled j  2b44f2337fa8: P2 M Ground Theory Heights  Heights Lower Bound Free Line line Data Scaled j  2b44f2337fa8
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Line line Data Scaled j  2b44f2337fa8 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Line line Data Scaled j  2b44f2337fa8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/Counterexample/Objects.lean#L85-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/Counterexample/Objects.lean#L85-L86

import Mathlib
import Definitions.hex_22.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_IsFrameOverLine
import Definitions.hex_a1.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_PermFinTwoUniv
import Definitions.hex_53.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_IsSmoothHermConstLine
import Definitions.hex_33.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_PCurveDivVertical
import Definitions.hex_8e.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsAntisym
import Definitions.hex_8c.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_Counterexample_Objects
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
open scoped Matrix ComplexOrder
open GroundTheory.Heights₂.Heights.LowerBoundFree.Line

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_lineDataScaled_j__2b44f2337fa8 (II : IntersectionSystem) (hII) (c : ℝ) (hc : 0 < c) :
    (lineDataScaled II hII c hc).j' = 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«Line».«lineDataScaled_j'» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_lineDataScaled_j__2b44f2337fa8
