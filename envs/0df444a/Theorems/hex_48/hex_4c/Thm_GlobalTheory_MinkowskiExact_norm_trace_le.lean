-- Prove2me | Theorems.hex_48.hex_4c.Thm_GlobalTheory_MinkowskiExact_norm_trace_le
-- name    : GlobalTheory.MinkowskiExact.norm_trace_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:47:12.111427+00:00
-- url     : https://prove2.me/theorems/484c4ddd-7ba3-4e22-8a2b-cf3837801d65
-- title:
--   Minkowski Exact: norm trace le
-- statement:
--   The Minkowski Exact construction uses the norm trace le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardDvdSumTracePow.lean#L85-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CardDvdSumTracePow.lean#L85-L90

import Mathlib
import Definitions.hex_bf.hex_8b.Def_Formalism_FlagUnipotentLattices_MemOfOrthogonalAnisotropic
import Definitions.hex_26.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardFiniteSubgroupGLIntDvd
import Definitions.hex_10.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardDvdSumTracePow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.MinkowskiExact
open Polynomial

theorem GlobalTheory.MinkowskiExact.norm_trace_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) {m : ℕ} (hm : m ≠ 0) (h : A ^ m = 1) :
    ‖A.trace‖ ≤ n := by sorry
