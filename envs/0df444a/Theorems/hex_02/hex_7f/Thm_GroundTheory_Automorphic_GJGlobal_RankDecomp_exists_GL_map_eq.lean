-- Prove2me | Theorems.hex_02.hex_7f.Thm_GroundTheory_Automorphic_GJGlobal_RankDecomp_exists_GL_map_eq
-- name    : GroundTheory.Automorphic.GJGlobal.RankDecomp.exists_GL_map_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:43:17.941908+00:00
-- url     : https://prove2.me/theorems/027f624a-2d50-4906-ade2-91c361cf9c48
-- title:
--   Rank Decomp: exists GL map eq
-- statement:
--   The Rank Decomp construction uses the exists GL map eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalUnfoldRank.lean#L143-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalUnfoldRank.lean#L143-L199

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

theorem GroundTheory.Automorphic.GJGlobal.RankDecomp.exists_GL_map_eq (hk : k ≤ n) {W : Submodule K (Fin n → K)} (hW : finrank K W = k) :
    ∃ δ : GL (Fin n) K, ∀ v, v ∈ W ↔ (δ : Matrix (Fin n) (Fin n) K).mulVec v ∈ U0 k := by sorry
