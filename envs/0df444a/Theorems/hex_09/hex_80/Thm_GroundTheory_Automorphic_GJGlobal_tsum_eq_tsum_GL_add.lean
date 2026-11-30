-- Prove2me | Theorems.hex_09.hex_80.Thm_GroundTheory_Automorphic_GJGlobal_tsum_eq_tsum_GL_add
-- name    : GroundTheory.Automorphic.GJGlobal.tsum_eq_tsum_GL_add
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:47:53.710874+00:00
-- url     : https://prove2.me/theorems/0980148b-578a-482b-a70e-a82d0f5feac7
-- title:
--   GJGlobal: tsum eq tsum GL add
-- statement:
--   The GJGlobal construction uses the tsum eq tsum GL add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalRank.lean#L53-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalRank.lean#L53-L62

import Mathlib
import Definitions.hex_d1.hex_c2.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GJGlobal
variable {K : Type*} [Field K] {n : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]

theorem GroundTheory.Automorphic.GJGlobal.tsum_eq_tsum_GL_add {f : Matrix (Fin n) (Fin n) K → E} (hf : Summable f) :
    ∑' ξ, f ξ = ∑' γ : GL (Fin n) K, f γ + ∑' ξ : {ξ : Matrix (Fin n) (Fin n) K // ξ.det = 0}, f ξ := by sorry
