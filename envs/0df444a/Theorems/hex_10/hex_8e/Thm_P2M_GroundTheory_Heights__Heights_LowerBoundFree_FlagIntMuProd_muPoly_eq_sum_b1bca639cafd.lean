-- Prove2me | Theorems.hex_10.hex_8e.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuProd_muPoly_eq_sum_b1bca639cafd
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuProd_muPoly_eq_sum_b1bca639cafd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:41:04.044143+00:00
-- url     : https://prove2.me/theorems/108e9130-d3bc-5675-b9f2-51083e1bbf95
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu Prod mu Poly eq sum b1bca639cafd: P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu Prod mu Poly eq sum b1bca639cafd
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu Prod mu Poly eq sum b1bca639cafd construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu Prod mu Poly eq sum b1bca639cafd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagIntMuProd.lean#L23-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagIntMuProd.lean#L23-L29

import Mathlib
import Definitions.hex_a1.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_PermFinTwoUniv
import Definitions.hex_ef.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagIntMuProd
import Definitions.hex_fb.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntMuProdSlice
import Definitions.hex_c1.hex_11.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntMuProd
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
open MvPolynomial
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagIntMuProd
variable (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ)
omit [DecidableEq Ψ]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuProd_muPoly_eq_sum_b1bca639cafd : muPoly Ψ N j = ∑ τ, rename (sliceEmb τ) (muOne N j) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FlagIntMuProd».«muPoly_eq_sum» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuProd_muPoly_eq_sum_b1bca639cafd
