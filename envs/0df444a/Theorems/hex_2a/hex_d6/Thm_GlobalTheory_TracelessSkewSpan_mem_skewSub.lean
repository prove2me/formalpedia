-- Prove2me | Theorems.hex_2a.hex_d6.Thm_GlobalTheory_TracelessSkewSpan_mem_skewSub
-- name    : GlobalTheory.TracelessSkewSpan.mem_skewSub
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:45:56.67292+00:00
-- url     : https://prove2.me/theorems/2ad6f1da-f2b1-4857-b151-370fae7f9e2a
-- title:
--   Traceless Skew Span: mem skew Sub
-- statement:
--   The Traceless Skew Span construction uses the mem skew Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryLieAlgebraSpanned.lean#L27-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryLieAlgebraSpanned.lean#L27-L28

import Mathlib
import Definitions.hex_80.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLieAlgebraSpanned
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.TracelessSkewSpan
variable {r : ℕ}

theorem GlobalTheory.TracelessSkewSpan.mem_skewSub {A Y : Matrix (Fin r) (Fin r) ℂ} :
    Y ∈ skewSub A ↔ Yᵀ * A + A * Y.map (starRingEnd ℂ) = 0 := by sorry
