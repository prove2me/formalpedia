-- Prove2me | Theorems.hex_31.hex_ac.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HodgeFlagArith_hyps_inhabited_980da6c09685
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_HodgeFlagArith_hyps_inhabited_980da6c09685
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:21:57.773496+00:00
-- url     : https://prove2.me/theorems/31acb3d2-6daa-4e88-b6b3-d0ffbc4fda68
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Hodge Flag Arith hyps inhabited 980da6c09685: P2 M Ground Theory Heights  Heights Lower Bound Free Hodge Flag Arith hyps inhabited 980da6c09685
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Hodge Flag Arith hyps inhabited 980da6c09685 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Hodge Flag Arith hyps inhabited 980da6c09685 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/StatementsHodgeFlag.lean#L145-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/StatementsHodgeFlag.lean#L145-L147

import Mathlib
import Definitions.hex_b6.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_FlagLine
import Definitions.hex_08.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MixedFieldContraction_GenericFibreKerTarget
import Definitions.hex_ec.hex_a7.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsHodgeFlag
import Theorems.hex_c0.hex_fa.Thm_P2M_GroundTheory_Heights__Heights_Inter_DegreeGeneric_hyps_inhabited_36d80aab7c4b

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_HodgeFlagArith_hyps_inhabited_980da6c09685 :
    Nonempty (PlueckerData Line.lineDataZero × AdaptedBasis (Line.lineHodge Line.zeroSystem fun _ _ => le_rfl)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«HodgeFlagArith».«hyps_inhabited» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_HodgeFlagArith_hyps_inhabited_980da6c09685
