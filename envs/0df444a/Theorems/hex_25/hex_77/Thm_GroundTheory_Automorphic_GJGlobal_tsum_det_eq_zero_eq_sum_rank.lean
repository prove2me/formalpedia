-- Prove2me | Theorems.hex_25.hex_77.Thm_GroundTheory_Automorphic_GJGlobal_tsum_det_eq_zero_eq_sum_rank
-- name    : GroundTheory.Automorphic.GJGlobal.tsum_det_eq_zero_eq_sum_rank
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:47:48.774305+00:00
-- url     : https://prove2.me/theorems/2577a7f6-8f97-4430-a0d3-433ce1707830
-- title:
--   GJGlobal: tsum det eq zero eq sum rank
-- statement:
--   The GJGlobal construction uses the tsum det eq zero eq sum rank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalRank.lean#L64-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalRank.lean#L64-L88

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

theorem GroundTheory.Automorphic.GJGlobal.tsum_det_eq_zero_eq_sum_rank {f : Matrix (Fin n) (Fin n) K → E} (hf : Summable f) :
    ∑' ξ : {ξ : Matrix (Fin n) (Fin n) K // ξ.det = 0}, f ξ =
      ∑ r : Fin n, ∑' ξ : {ξ : Matrix (Fin n) (Fin n) K // ξ.rank = r}, f ξ := by sorry
