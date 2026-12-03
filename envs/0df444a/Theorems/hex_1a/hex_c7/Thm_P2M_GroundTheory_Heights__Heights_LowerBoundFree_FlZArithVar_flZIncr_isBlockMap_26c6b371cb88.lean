-- Prove2me | Theorems.hex_1a.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlZArithVar_flZIncr_isBlockMap_26c6b371cb88
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlZArithVar_flZIncr_isBlockMap_26c6b371cb88
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T23:00:05.610725+00:00
-- url     : https://prove2.me/theorems/1ac7844c-eb7c-5088-9c25-92d0a2772eb3
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Fl ZArith Var fl ZIncr is Block Map 26c6b371cb88: P2 M Ground Theory Heights  Heights Lower Bound Free Fl ZArith Var fl ZIncr is Block Map 26c6b371
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Fl ZArith Var fl ZIncr is Block Map 26c6b371cb88 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Fl ZArith Var fl ZIncr is Block Map 26c6b371cb88 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PFlZArithVar.lean#L95-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PFlZArithVar.lean#L95-L98

import Mathlib
import Definitions.hex_ab.hex_f4.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StatementsFlZArithVar
import Definitions.hex_1c.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StatementsFlZIdealEqCoord
import Definitions.hex_00.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagArithVar
import Definitions.hex_73.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PBlockRatioAlg
import Definitions.hex_ce.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PFlZArithVar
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
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlZArithVar
variable (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ)
omit [Fintype Ψ] [DecidableEq Ψ]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlZArithVar_flZIncr_isBlockMap_26c6b371cb88 : IsBlockMap id (flZIncr Ψ N) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FlZArithVar».«flZIncr_isBlockMap» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlZArithVar_flZIncr_isBlockMap_26c6b371cb88
