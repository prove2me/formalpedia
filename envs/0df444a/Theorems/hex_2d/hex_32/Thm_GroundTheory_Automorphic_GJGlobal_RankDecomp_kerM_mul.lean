-- Prove2me | Theorems.hex_2d.hex_32.Thm_GroundTheory_Automorphic_GJGlobal_RankDecomp_kerM_mul
-- name    : GroundTheory.Automorphic.GJGlobal.RankDecomp.kerM_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:42:32.982739+00:00
-- url     : https://prove2.me/theorems/2d32a40e-d99b-5943-8bdc-111cdba256b0
-- title:
--   Rank Decomp: ker M mul
-- statement:
--   The Rank Decomp construction uses the ker M mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalUnfoldRank.lean#L102-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalUnfoldRank.lean#L102-L104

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

theorem GroundTheory.Automorphic.GJGlobal.RankDecomp.kerM_mul (Z : Matrix (Fin n) (Fin n) K) (γ : GL (Fin n) K) (v : Fin n → K) :
    v ∈ kerM (Z * (γ : Matrix (Fin n) (Fin n) K)) ↔ (γ : Matrix (Fin n) (Fin n) K).mulVec v ∈ kerM Z := by sorry
