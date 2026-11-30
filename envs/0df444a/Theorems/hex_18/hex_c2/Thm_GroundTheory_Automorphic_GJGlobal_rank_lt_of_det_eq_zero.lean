-- Prove2me | Theorems.hex_18.hex_c2.Thm_GroundTheory_Automorphic_GJGlobal_rank_lt_of_det_eq_zero
-- name    : GroundTheory.Automorphic.GJGlobal.rank_lt_of_det_eq_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:09:06.870113+00:00
-- url     : https://prove2.me/theorems/18c2c160-866d-58d7-8c87-30b380f69bf8
-- title:
--   GJGlobal: rank lt of det eq zero
-- statement:
--   The GJGlobal construction uses the rank lt of det eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalRank.lean#L25-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalRank.lean#L25-L32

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

theorem GroundTheory.Automorphic.GJGlobal.rank_lt_of_det_eq_zero {ξ : Matrix (Fin n) (Fin n) K} (h : ξ.det = 0) : ξ.rank < n := by sorry
