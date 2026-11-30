-- Prove2me | Theorems.hex_46.hex_ff.Thm_GroundTheory_Automorphic_GJGlobal_RankDecomp_mulVec_mem_U0_iff
-- name    : GroundTheory.Automorphic.GJGlobal.RankDecomp.mulVec_mem_U0_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:42:43.020186+00:00
-- url     : https://prove2.me/theorems/46ff847e-e706-59b5-9ead-c0df158f3e2b
-- title:
--   Rank Decomp: mul Vec mem U0 iff
-- statement:
--   The Rank Decomp construction uses the mul Vec mem U0 iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalUnfoldRank.lean#L87-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalUnfoldRank.lean#L87-L94

import Mathlib
import Definitions.hex_93.hex_4b.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_SingleMemInitialCoordSubspace
import Definitions.hex_b6.hex_62.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalUnfoldRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Function Module
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJGlobal
open GroundTheory.Automorphic.GJGlobal.RankDecomp
variable {K : Type*} [Field K] {n : ℕ} (k : ℕ)
variable {k}

theorem GroundTheory.Automorphic.GJGlobal.RankDecomp.mulVec_mem_U0_iff {p : GL (Fin n) K} (hp : p ∈ parabolic k) (v : Fin n → K) :
    (p : Matrix (Fin n) (Fin n) K).mulVec v ∈ U0 k ↔ v ∈ U0 k := by sorry
