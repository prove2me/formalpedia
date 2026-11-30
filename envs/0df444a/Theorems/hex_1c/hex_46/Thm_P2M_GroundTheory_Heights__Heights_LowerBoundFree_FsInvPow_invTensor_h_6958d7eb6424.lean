-- Prove2me | Theorems.hex_1c.hex_46.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FsInvPow_invTensor_h_6958d7eb6424
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FsInvPow_invTensor_h_6958d7eb6424
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:52:56.339404+00:00
-- url     : https://prove2.me/theorems/1c46cc41-a920-5da3-b3c4-20cd0ab23d1a
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Fs Inv Pow inv Tensor h 6958d7eb6424: P2 M Ground Theory Heights  Heights Lower Bound Free Fs Inv Pow inv Tensor h 6958d7eb6424
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Fs Inv Pow inv Tensor h 6958d7eb6424 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Fs Inv Pow inv Tensor h 6958d7eb6424 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFsInvPow.lean#L45-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFsInvPow.lean#L45-L57

import Mathlib
import Definitions.hex_58.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagGrassSteps
import Definitions.hex_8e.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsAntisym
import Definitions.hex_8a.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFsInvPow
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
open GroundTheory.Heights₂.Heights.LowerBoundFree.FsInvPow
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FsInvPow_invTensor_h_6958d7eb6424 {z : (Σ k, ι k) → ℂ} (hz : ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0) : (invTensor ι).h z = 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FsInvPow».«invTensor_h» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FsInvPow_invTensor_h_6958d7eb6424
