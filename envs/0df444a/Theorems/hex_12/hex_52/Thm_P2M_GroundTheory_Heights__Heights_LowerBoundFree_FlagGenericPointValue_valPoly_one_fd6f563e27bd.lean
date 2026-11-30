-- Prove2me | Theorems.hex_12.hex_52.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagGenericPointValue_valPoly_one_fd6f563e27bd
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagGenericPointValue_valPoly_one_fd6f563e27bd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:50:56.490628+00:00
-- url     : https://prove2.me/theorems/1252534d-456b-56bb-a8bf-4931a44630e9
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Flag Generic Point Value val Poly one fd6f563e27bd: P2 M Ground Theory Heights  Heights Lower Bound Free Flag Generic Point Value val Poly one fd6f
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Flag Generic Point Value val Poly one fd6f563e27bd construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Flag Generic Point Value val Poly one fd6f563e27bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PTwinFlagGenPtValue.lean#L61-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PTwinFlagGenPtValue.lean#L61-L62

import Mathlib
import Definitions.hex_dc.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_HypLineBis
import Definitions.hex_59.hex_fc.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PTwinFlagGenPtValue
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
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagGenericPointValue
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  {y : (Σ k, ι k) → Ω} {z : (Σ k, ι k) → ℂ}
variable {σ : Type}

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagGenericPointValue_valPoly_one_fd6f563e27bd : ValPoly y z (1 : MvPolynomial σ Ω) 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FlagGenericPointValue».«valPoly_one» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagGenericPointValue_valPoly_one_fd6f563e27bd
