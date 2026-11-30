-- Prove2me | Theorems.hex_11.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagPolynomialValue_isValueAt_sum_736b290ca2bd
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagPolynomialValue_isValueAt_sum_736b290ca2bd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:52:48.773809+00:00
-- url     : https://prove2.me/theorems/11a7fb13-1a8e-4a1e-b9c4-887d8259f051
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Flag Polynomial Value is Value At sum 736b290ca2bd: P2 M Ground Theory Heights  Heights Lower Bound Free Flag Polynomial Value is Value At sum 736b
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Flag Polynomial Value is Value At sum 736b290ca2bd construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Flag Polynomial Value is Value At sum 736b290ca2bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PTwinFlagPolyValue.lean#L20-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PTwinFlagPolyValue.lean#L20-L29

import Mathlib
import Definitions.hex_dc.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_HypLineMore
import Definitions.hex_ec.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Values
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_dd.hex_43.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PTwinFlagPolyValue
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo FlagModelAlt
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagPolynomialValue
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagPolynomialValue_isValueAt_sum_736b290ca2bd {y : (Σ k, ι k) → Ω} {z : (Σ k, ι k) → ℂ} {α : Type} (s : Finset α) (f : α → Ω)
    (g : α → ℂ) (h : ∀ a ∈ s, IsValueAt y (f a) z (g a)) :
    IsValueAt y (∑ a ∈ s, f a) z (∑ a ∈ s, g a) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FlagPolynomialValue».«isValueAt_sum» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagPolynomialValue_isValueAt_sum_736b290ca2bd
