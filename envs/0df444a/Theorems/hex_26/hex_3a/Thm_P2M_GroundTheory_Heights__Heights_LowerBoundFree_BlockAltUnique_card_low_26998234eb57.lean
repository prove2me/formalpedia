-- Prove2me | Theorems.hex_26.hex_3a.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_card_low_26998234eb57
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_card_low_26998234eb57
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T12:02:09.94878+00:00
-- url     : https://prove2.me/theorems/263a14b5-2b1f-5eeb-8e86-7398ccc2e776
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Block Alt Unique card low 26998234eb57: P2 M Ground Theory Heights  Heights Lower Bound Free Block Alt Unique card low 26998234eb57
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Block Alt Unique card low 26998234eb57 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Block Alt Unique card low 26998234eb57 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PBlockAltUnique.lean#L96-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PBlockAltUnique.lean#L96-L98

import Mathlib
import Definitions.hex_d5.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntProjection
import Definitions.hex_67.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PBlockAltUnique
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
open MvPolynomial Equiv
open GroundTheory.Heights₂.Heights.LowerBoundFree.BlockAltUnique
variable (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ)
omit [Fintype Ψ] [DecidableEq Ψ]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_card_low_26998234eb57 (hj : j ≤ N) : (Finset.univ.filter fun i : Fin N => (i : ℕ) < j).card = j := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«BlockAltUnique».«card_low» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_card_low_26998234eb57
