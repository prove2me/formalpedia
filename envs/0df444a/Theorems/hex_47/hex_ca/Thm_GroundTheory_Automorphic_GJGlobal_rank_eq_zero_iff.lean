-- Prove2me | Theorems.hex_47.hex_ca.Thm_GroundTheory_Automorphic_GJGlobal_rank_eq_zero_iff
-- name    : GroundTheory.Automorphic.GJGlobal.rank_eq_zero_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:50:46.823047+00:00
-- url     : https://prove2.me/theorems/47ca2322-35ac-4164-bc12-6523645a7d62
-- title:
--   GJGlobal: rank eq zero iff
-- statement:
--   The GJGlobal construction uses the rank eq zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalRank.lean#L34-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalRank.lean#L34-L43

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

theorem GroundTheory.Automorphic.GJGlobal.rank_eq_zero_iff {ξ : Matrix (Fin n) (Fin n) K} : ξ.rank = 0 ↔ ξ = 0 := by sorry
