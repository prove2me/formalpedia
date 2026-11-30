-- Prove2me | Theorems.hex_45.hex_2c.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorPos_mCoordIdeal_le_706453e8e72e
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorPos_mCoordIdeal_le_706453e8e72e
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:26:34.185141+00:00
-- url     : https://prove2.me/theorems/452c2fc5-7021-5f10-a52f-e6e1d61502bb
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Vert Factor Pos m Coord Ideal le 706453e8e72e: P2 M Ground Theory Heights  Heights Lower Bound Free Vert Factor Pos m Coord Ideal le 706453e8e72e
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Vert Factor Pos m Coord Ideal le 706453e8e72e construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Vert Factor Pos m Coord Ideal le 706453e8e72e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PVertFactorPos.lean#L37-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PVertFactorPos.lean#L37-L46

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorPos_mCoordIdeal_le_706453e8e72e {Ω : Type} [Field Ω] {y : (Σ k, ι k) → Ω} {z : (Σ k, ι k) → ℂ}
    (hz : z ∈ mcPts (mCoordIdeal y)) : mCoordIdeal y ≤ mCoordIdeal z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«VertFactorPos».«mCoordIdeal_le» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorPos_mCoordIdeal_le_706453e8e72e
