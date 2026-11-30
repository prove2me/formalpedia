-- Prove2me | Theorems.hex_33.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagImageGrass_toOnePipe_genTop_456cdbea18d9
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagImageGrass_toOnePipe_genTop_456cdbea18d9
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:51:14.906457+00:00
-- url     : https://prove2.me/theorems/33ec18a3-f87f-4bcf-b324-433b2a2d16a2
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Flag Image Grass to One Pipe gen Top 456cdbea18d9: P2 M Ground Theory Heights  Heights Lower Bound Free Flag Image Grass to One Pipe gen Top 456cdb
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Flag Image Grass to One Pipe gen Top 456cdbea18d9 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Flag Image Grass to One Pipe gen Top 456cdbea18d9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagImageGrass.lean#L96-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagImageGrass.lean#L96-L99

import Mathlib
import Definitions.hex_58.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagGrassSteps
import Definitions.hex_53.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ImageCoord
import Definitions.hex_97.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagImageGrass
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 Matrix
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagImageGrass
variable (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ) (hN : j + (N - j) = N)

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagImageGrass_toOnePipe_genTop_456cdbea18d9 (τ : Ψ) :
    (genTop Ψ N j hN τ).map (toOnePipe Ψ N j hN) = onePipe (genZ Ψ N j (Fintype.equivFin Ψ τ)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FlagImageGrass».«toOnePipe_genTop» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagImageGrass_toOnePipe_genTop_456cdbea18d9
