-- Prove2me | Theorems.hex_20.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorPos_mem_mCoordIdeal_iff_of_homog_49b53f892bb1
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorPos_mem_mCoordIdeal_iff_of_homog_49b53f892bb1
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:26:33.872133+00:00
-- url     : https://prove2.me/theorems/20d9cb21-4b80-578a-a25b-65f548551823
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Vert Factor Pos mem m Coord Ideal iff of homog 49b53f892bb1: P2 M Ground Theory Heights  Heights Lower Bound Free Vert Factor Pos mem m Coord Ideal
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Vert Factor Pos mem m Coord Ideal iff of homog 49b53f892bb1 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Vert Factor Pos mem m Coord Ideal iff of homog 49b53f892bb1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PVertFactorPos.lean#L21-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PVertFactorPos.lean#L21-L28

import Mathlib
import Definitions.hex_1d.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsVertFactorPos
import Definitions.hex_16.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenFibreHomog
import Definitions.hex_10.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorPos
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
open GroundTheory.Heights₂.Heights.LowerBoundFree.VertFactorPos
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorPos_mem_mCoordIdeal_iff_of_homog_49b53f892bb1 {Ω : Type} [Field Ω] (y : (Σ k, ι k) → Ω) {F : MRing ι}
    {d : K → ℕ} (hF : IsMultiHomog F d) : F ∈ mCoordIdeal y ↔ aeval y F = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«VertFactorPos».«mem_mCoordIdeal_iff_of_homog» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorPos_mem_mCoordIdeal_iff_of_homog_49b53f892bb1
