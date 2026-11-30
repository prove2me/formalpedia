-- Prove2me | Theorems.hex_23.hex_df.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_LintegralFibSum_measurable_jacN_4767fc39f727
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_LintegralFibSum_measurable_jacN_4767fc39f727
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:51:53.956448+00:00
-- url     : https://prove2.me/theorems/23dfd54c-0872-56d2-83ed-cb22ca5c6b79
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Lintegral Fib Sum measurable jac N 4767fc39f727: P2 M Ground Theory Heights  Heights Lower Bound Free Lintegral Fib Sum measurable jac N 4767fc39f7
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Lintegral Fib Sum measurable jac N 4767fc39f727 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Lintegral Fib Sum measurable jac N 4767fc39f727 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/LintegralFibSum.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/LintegralFibSum.lean#L15-L18

import Mathlib
import Definitions.hex_4f.hex_2b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeG
import Definitions.hex_6e.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_LintegralFibSum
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
open MeasureTheory Set Filter Function ReciprocityTheory.ChartRestriction.G.Geo
open GroundTheory.Heights₂.Heights.LowerBoundFree.LintegralFibSum
variable {e : ℕ}

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_LintegralFibSum_measurable_jacN_4767fc39f727 (Q : (Fin e → ℂ) → (Fin e → ℂ)) : Measurable (jacN Q) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«LintegralFibSum».«measurable_jacN» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_LintegralFibSum_measurable_jacN_4767fc39f727
