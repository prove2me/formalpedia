-- Prove2me | Theorems.hex_30.hex_0a.Thm_GlobalTheory_K5_mem_dlogSub
-- name    : GlobalTheory.K5.mem_dlogSub
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:56:40.107484+00:00
-- url     : https://prove2.me/theorems/300aee0a-2522-4378-abe2-409d84f1ffa3
-- title:
--   K5: mem dlog Sub
-- statement:
--   The K5 construction uses the mem dlog Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsIsDlog.lean#L25-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsIsDlog.lean#L25-L48

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_7b.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsDlog
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5 Polynomial
open GlobalTheory GlobalTheory.K5

theorem GlobalTheory.K5.mem_dlogSub (p : ℕ) [Fact p.Prime] (n : ℕ) (w : On p n) : w ∈ dlogSub p n := by sorry
